/**
 * 混乱揭棋（全乱揭棋）启发式 AI
 *
 * UMD 模块：
 * - 浏览器环境通过 window.JieqiEngine 获取规则引擎，挂载到 window.JieqiAI
 * - Node 环境通过 require('./engine.js') 获取规则引擎，通过 module.exports 导出
 *
 * 核心原则：
 * - 绝不读取任何暗子的 hidden 字段，仅使用公开棋盘与 remainingPool(state)
 * - 采用迭代加深 + Alpha-Beta + 翻子期望值（枚举剩余暗子池中所有颜色×棋种组合按个数加权平均）
 * - 置换表（Zobrist 64 位哈希，公开局面 + 剩余暗子池 + 轮走方）复用搜索结果；
 *   搜索路径上的重复局面按局面优劣给和棋打分（厌和因子 contempt），占优时主动避开重复、
 *   劣势时仍愿意求和；根部走入三次重复时同样按优劣打分，若为长将判负则按判负处理
 * - 档位：
 *   - 1 级：搜索 1 层，根走法加 [0, 150) 均匀随机噪声
 *   - 2 级：搜索 3 层，根走法加 [0, 20) 均匀随机噪声
 *   - 3 级：搜索 5 层，无噪声，节点上限 300 万（设计稿 L3 规格），超时返回当前已完成最优步
 * - 注意：搜索中吃暗子（翻子除外）不扣减剩余暗子池——被吃暗子的真实身份在搜索中未知，
 *   按 v1 的近似处理（池中仍计入该子，评估偏差很小）；翻子步的池扣减按期望枚举处理
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'));
  } else {
    root.JieqiAI = factory(root.JieqiEngine);
  }
})(typeof globalThis !== 'undefined' ? globalThis : this, function (Engine) {
  'use strict';

  const COLS = Engine.COLS;
  const ROWS = Engine.ROWS;
  const BOARD_SIZE = Engine.BOARD_SIZE;
  const RED = Engine.RED;
  const BLACK = Engine.BLACK;

  // 子力基础分值（按规格定义）
  const PIECE_VALUE = {
    R: 600,
    H: 270,
    C: 300,
    P: 60, // 未过河兵；过河兵为 120
    A: 120,
    E: 120,
    K: 100000,
  };
  const CROSSED_PAWN_VALUE = 120;
  // 剩余暗子池中兵/卒的均值（60 与 120 的中点，确保对称暗子池下暗子净值为 0）
  const DARK_PAWN_VALUE = 90;

  const KING_WIN_SCORE = 100000;
  const NO_MOVES_SCORE = 99000;
  const VMAX = 100100;
  const INF = 10000000;

  // 置换表容量上限（单个 chooseMove 内，超出后停止写入新条目）
  const TT_MAX_ENTRIES = 200000;

  // 搜索路径重复 / 根部三次重复的和棋打分上限（分值），见 repetitionDrawScore
  const DRAW_SCORE_CAP = 300;

  // ---- Zobrist 哈希（置换表与搜索路径重复检测）----
  // 对公开局面（棋盘公开身份 + 剩余暗子池 + 轮走方）做 64 位哈希。
  // 暗子只按位置棋种与所在半场计入（与 Engine.positionKey 的公开信息一致），绝不使用 hidden。
  // 随机数由固定种子 splitmix64 生成，保证结果可复现。
  function splitmix64(seed) {
    let s = BigInt(seed);
    return function () {
      s = (s + 0x9e3779b97f4a7c15n) & 0xffffffffffffffffn;
      let z = s;
      z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & 0xffffffffffffffffn;
      z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & 0xffffffffffffffffn;
      return (z ^ (z >> 31n)) & 0xffffffffffffffffn;
    };
  }

  const PIECE_CODE_TYPES = ['R', 'H', 'E', 'A', 'K', 'C', 'P'];
  const POOL_CODE_TYPES = ['R', 'H', 'E', 'A', 'C', 'P'];

  // 棋子公开身份编码：明子 0..13（棋种×颜色），暗子 14..25（位置棋种×颜色）
  function pieceHashCode(piece) {
    if (piece.dark) {
      const t = POOL_CODE_TYPES.indexOf(piece.positionType || piece.type);
      if (t < 0) throw new Error('未知暗子位置棋种: ' + (piece.positionType || piece.type));
      return 14 + t * 2 + (piece.color === RED ? 0 : 1);
    }
    const t = PIECE_CODE_TYPES.indexOf(piece.type);
    if (t < 0) throw new Error('未知棋种: ' + piece.type);
    return t * 2 + (piece.color === RED ? 0 : 1);
  }

  const ZOBRIST_PIECE = [];
  const ZOBRIST_POOL = { red: [], black: [] };
  let ZOBRIST_SIDE = 0n;
  (function initZobrist() {
    const rnd = splitmix64(0x12345678);
    for (let sq = 0; sq < BOARD_SIZE; sq++) {
      const row = [];
      for (let c = 0; c < 26; c++) row.push(rnd());
      ZOBRIST_PIECE.push(row);
    }
    for (let ci = 0; ci < 2; ci++) {
      const color = ci === 0 ? 'red' : 'black';
      for (let ti = 0; ti < 6; ti++) {
        const counts = [];
        for (let n = 0; n <= 5; n++) counts.push(rnd());
        ZOBRIST_POOL[color].push(counts);
      }
    }
    ZOBRIST_SIDE = rnd();
  })();

  // 从头计算公开局面的 Zobrist 哈希（用于初始化与校验增量维护）
  function computeHash(board, pool, side) {
    let h = 0n;
    for (let i = 0; i < BOARD_SIZE; i++) {
      const p = board[i];
      if (p) h ^= ZOBRIST_PIECE[i][pieceHashCode(p)];
    }
    for (let ci = 0; ci < 2; ci++) {
      const color = ci === 0 ? 'red' : 'black';
      const pc = pool[color];
      for (let ti = 0; ti < 6; ti++) {
        h ^= ZOBRIST_POOL[color][ti][pc[POOL_CODE_TYPES[ti]]];
      }
    }
    if (side === BLACK) h ^= ZOBRIST_SIDE;
    return h;
  }

  function findKingIdx(board, color) {
    for (let i = 0; i < BOARD_SIZE; i++) {
      const p = board[i];
      if (p && !p.dark && p.type === 'K' && p.color === color) return i;
    }
    return -1;
  }

  /**
   * 重复局面（和棋）的打分（从 moveSide 视角）：
   * 局面占优时和棋是坏事（返回负分，主动避开），劣势时和棋是好事（返回正分，愿意求和），
   * 均势时约 0 分。已分胜负的局面（将帅受威胁/无子可走）不按和棋算，直接返回评估分。
   */
  function repetitionDrawScore(board, pool, turn, moveSide) {
    const e = evaluateBoard(board, pool, turn, moveSide);
    if (e >= 10000 || e <= -10000) return e;
    const c = Math.max(-DRAW_SCORE_CAP, Math.min(DRAW_SCORE_CAP, e * 0.5));
    return 0 - c;
  }

  /**
   * 判断根部这一步走完后是否构成“长将判负”：
   * 该局面在实际对局历史中已出现 count 次，本步走完后将出现 count+1 次；
   * 若达到 3 次，且行棋方在循环内的每一步都将军，则行棋方长将判负。
   * @param {string[]|null} posHistory 实际对局的局面键历史（index = 半回合数）
   * @param {boolean[]|null} checkFlags 实际对局每半回合是否将军（checkFlags[p-1] 对应第 p 个半回合）
   * @param {number} currentPlies 走这步之前的半回合数
   * @param {string} moveSide 行棋方
   * @param {string} key 走完这步后的局面键
   * @returns {boolean}
   */
  function isLongCheckLoss(posHistory, checkFlags, currentPlies, moveSide, key) {
    if (!posHistory || !checkFlags) return false;
    let firstIdx = -1;
    let count = 0;
    for (let i = 0; i < posHistory.length; i++) {
      if (posHistory[i] === key) {
        if (firstIdx < 0) firstIdx = i;
        count++;
      }
    }
    if (count + 1 < 3 || firstIdx < 0) return false;
    // 循环内的半回合：第 p 个半回合（1-based），p 奇数红方走、偶数黑方走；
    // 本步是第 currentPlies+1 个半回合，且本步将军（调用方已确认）
    const newPlies = currentPlies + 1;
    const moverParity = newPlies % 2;
    for (let p = firstIdx + 1; p <= newPlies; p++) {
      if (p % 2 !== moverParity) continue;
      if (p === newPlies) continue; // 本步，调用方已确认将军
      if (!checkFlags[p - 1]) return false;
    }
    return true;
  }

  /**
   * 对搜索路径上的重复局面分类：若循环内某方每步都将军，则该方长将判负，否则判和。
   * 路径栈 pathStack[0] 为根（gaveCheck=false），pathStack[i]（i>=1）为第 i 步后的局面，
   * 其 gaveCheck 表示第 i 步是否将军、sideToMove 表示该局面的轮走方。
   * 当前局面（未入栈）是第 L 步后的局面，L = pathStack.length；
   * 第 j 步（firstIdx+1..L）由 pathStack[j-1].sideToMove 走出，
   * 其是否将军为 pathStack[j].gaveCheck（j<L）或 currentGaveCheck（j=L）。
   * @param {Array} pathStack 搜索路径栈，每项 {hash, gaveCheck, sideToMove}
   * @param {number} firstIdx 该局面在路径中首次出现的下标
   * @param {boolean} currentGaveCheck 走到当前局面的一步是否将军
   * @returns {{kind: 'long-check', loser: string} | {kind: 'repetition'}}
   */
  function classifyPathCycle(pathStack, firstIdx, currentGaveCheck) {
    let redAll = true;
    let blackAll = true;
    let redHas = false;
    let blackHas = false;
    const L = pathStack.length;
    for (let j = firstIdx + 1; j <= L; j++) {
      const moverSide = pathStack[j - 1].sideToMove;
      const gaveCheck = j < L ? pathStack[j].gaveCheck : currentGaveCheck;
      if (moverSide === RED) {
        redHas = true;
        if (!gaveCheck) redAll = false;
      } else {
        blackHas = true;
        if (!gaveCheck) blackAll = false;
      }
    }
    if (redHas && redAll && !(blackHas && blackAll)) return { kind: 'long-check', loser: RED };
    if (blackHas && blackAll && !(redHas && redAll)) return { kind: 'long-check', loser: BLACK };
    return { kind: 'repetition' };
  }

  // 预建明子不可变单例，搜索中 make/unmake 零对象分配
  const OPEN_PIECE = {
    red: {
      R: { type: 'R', color: RED, dark: false },
      H: { type: 'H', color: RED, dark: false },
      E: { type: 'E', color: RED, dark: false },
      A: { type: 'A', color: RED, dark: false },
      C: { type: 'C', color: RED, dark: false },
      P: { type: 'P', color: RED, dark: false },
      K: { type: 'K', color: RED, dark: false },
    },
    black: {
      R: { type: 'R', color: BLACK, dark: false },
      H: { type: 'H', color: BLACK, dark: false },
      E: { type: 'E', color: BLACK, dark: false },
      A: { type: 'A', color: BLACK, dark: false },
      C: { type: 'C', color: BLACK, dark: false },
      P: { type: 'P', color: BLACK, dark: false },
      K: { type: 'K', color: BLACK, dark: false },
    },
  };

  // 叶节点翻子增量评估时的占位子（仅用于阻挡射线/炮架/马腿/象眼，不计归属与子力）
  const DUMMY_BLOCKER = { type: 'X', color: 'none', dark: false };

  // 搜索中按高权重/高价值排序的翻子枚举顺序（利于期望节点剪枝尽早收敛）
  const OUTCOME_ORDER = [
    { color: RED, type: 'P' },
    { color: BLACK, type: 'P' },
    { color: RED, type: 'R' },
    { color: BLACK, type: 'R' },
    { color: RED, type: 'C' },
    { color: BLACK, type: 'C' },
    { color: RED, type: 'H' },
    { color: BLACK, type: 'H' },
    { color: RED, type: 'A' },
    { color: BLACK, type: 'A' },
    { color: RED, type: 'E' },
    { color: BLACK, type: 'E' },
  ];

  // 马步偏移（含蹩马腿偏移）
  const HORSE_STEPS = [
    [1, 0, 2, 1],
    [1, 0, 2, -1],
    [-1, 0, -2, 1],
    [-1, 0, -2, -1],
    [0, 1, 1, 2],
    [0, 1, -1, 2],
    [0, -1, 1, -2],
    [0, -1, -1, -2],
  ];

  const ORTHO_DIRS = [
    [1, 0],
    [-1, 0],
    [0, 1],
    [0, -1],
  ];

  const DIAG_1 = [
    [1, 1],
    [1, -1],
    [-1, 1],
    [-1, -1],
  ];

  const DIAG_2 = [
    [2, 2],
    [2, -2],
    [-2, 2],
    [-2, -2],
  ];

  function inPalace(x, y, side) {
    if (x < 3 || x > 5) return false;
    return side === BLACK ? (y >= 0 && y <= 2) : (y >= 7 && y <= 9);
  }

  function inOwnHalf(y, side) {
    return side === BLACK ? (y >= 0 && y <= 4) : (y >= 5 && y <= 9);
  }

  function hasCrossedRiver(y, side) {
    return side === RED ? y <= 4 : y >= 5;
  }

  function openPieceValue(type, color, y) {
    if (type === 'P') {
      return hasCrossedRiver(y, color) ? CROSSED_PAWN_VALUE : PIECE_VALUE.P;
    }
    return PIECE_VALUE[type] || 0;
  }

  function darkPoolPieceVal(type) {
    return type === 'P' ? DARK_PAWN_VALUE : (PIECE_VALUE[type] || 0);
  }

  /**
   * 计算单枚明子的子力 + 轻量位置/攻防分（始终返回非负值，由调用方按红黑加减）
   */
  function singleOpenPieceScore(type, color, x, y, redKingX, redKingY, blackKingX, blackKingY) {
    if (type === 'K') return 0;
    const val = openPieceValue(type, color, y);
    let posBonus = 0;
    const centerBonus = 4 - Math.abs(x - 4);

    if (color === RED) {
      if (type === 'R' || type === 'C' || type === 'H') {
        const dist = Math.abs(x - blackKingX) + Math.abs(y - blackKingY);
        if (dist <= 3) posBonus += 25;
        else if (y <= 4) posBonus += 10;
        posBonus += centerBonus * 2;
      } else if (type === 'A' || type === 'E') {
        if (y >= 5) posBonus += 12;
      } else if (type === 'P' && y <= 4) {
        posBonus += centerBonus * 3 + (4 - y) * 3;
      }
    } else {
      if (type === 'R' || type === 'C' || type === 'H') {
        const dist = Math.abs(x - redKingX) + Math.abs(y - redKingY);
        if (dist <= 3) posBonus += 25;
        else if (y >= 5) posBonus += 10;
        posBonus += centerBonus * 2;
      } else if (type === 'A' || type === 'E') {
        if (y <= 4) posBonus += 12;
      } else if (type === 'P' && y >= 5) {
        posBonus += centerBonus * 3 + (y - 5) * 3;
      }
    }

    return val + posBonus;
  }

  /**
   * 剥离所有暗子的 hidden 字段，确保 AI 绝不可能触及隐藏身份。
   */
  function sanitizeBoard(board) {
    const clean = new Array(BOARD_SIZE);
    for (let i = 0; i < BOARD_SIZE; i++) {
      const p = board[i];
      if (!p) {
        clean[i] = null;
      } else if (p.dark) {
        clean[i] = {
          type: p.positionType || p.type,
          positionType: p.positionType || p.type,
          color: p.color,
          dark: true,
        };
      } else {
        clean[i] = OPEN_PIECE[p.color][p.type];
      }
    }
    return clean;
  }

  function clonePool(pool) {
    return {
      red: {
        R: pool.red.R,
        H: pool.red.H,
        E: pool.red.E,
        A: pool.red.A,
        C: pool.red.C,
        P: pool.red.P,
      },
      black: {
        R: pool.black.R,
        H: pool.black.H,
        E: pool.black.E,
        A: pool.black.A,
        C: pool.black.C,
        P: pool.black.P,
      },
    };
  }

  function poolTotalCount(pool) {
    return (
      pool.red.R + pool.red.H + pool.red.E + pool.red.A + pool.red.C + pool.red.P +
      pool.black.R + pool.black.H + pool.black.E + pool.black.A + pool.black.C + pool.black.P
    );
  }

  /**
   * 统计单个格上指定棋子（明或暗）的合法步数与是否直接威胁对方将帅。
   * 返回打包整数：low 16 bit = 步数，bit 16 = 是否攻击到 oppKingIdx。
   */
  function scanSinglePiece(board, from, pType, moveSide, isDark, oppKingIdx) {
    const x = from % COLS;
    const y = (from - x) / COLS;
    let mob = 0;
    let threatensKing = 0;

    if (pType === 'R') {
      for (let d = 0; d < 4; d++) {
        const dx = ORTHO_DIRS[d][0];
        const dy = ORTHO_DIRS[d][1];
        let nx = x + dx;
        let ny = y + dy;
        while (nx >= 0 && nx < COLS && ny >= 0 && ny < ROWS) {
          const to = ny * COLS + nx;
          const target = board[to];
          if (!target) {
            mob++;
          } else {
            if (target.dark || target.color !== moveSide) {
              mob++;
              if (to === oppKingIdx) threatensKing = 1;
            }
            break;
          }
          nx += dx;
          ny += dy;
        }
      }
    } else if (pType === 'C') {
      for (let d = 0; d < 4; d++) {
        const dx = ORTHO_DIRS[d][0];
        const dy = ORTHO_DIRS[d][1];
        let nx = x + dx;
        let ny = y + dy;
        let jumped = false;
        while (nx >= 0 && nx < COLS && ny >= 0 && ny < ROWS) {
          const to = ny * COLS + nx;
          const target = board[to];
          if (!jumped) {
            if (!target) {
              mob++;
            } else {
              jumped = true;
            }
          } else if (target) {
            if (target.dark || target.color !== moveSide) {
              mob++;
              if (to === oppKingIdx) threatensKing = 1;
            }
            break;
          }
          nx += dx;
          ny += dy;
        }
      }
    } else if (pType === 'H') {
      for (let i = 0; i < 8; i++) {
        const s = HORSE_STEPS[i];
        const nx = x + s[2];
        const ny = y + s[3];
        if (nx < 0 || nx >= COLS || ny < 0 || ny >= ROWS) continue;
        if (board[(y + s[1]) * COLS + (x + s[0])] !== null) continue;
        const to = ny * COLS + nx;
        const target = board[to];
        if (!target || target.dark || target.color !== moveSide) {
          mob++;
          if (to === oppKingIdx) threatensKing = 1;
        }
      }
    } else if (pType === 'E') {
      for (let i = 0; i < 4; i++) {
        const dx = DIAG_2[i][0];
        const dy = DIAG_2[i][1];
        const nx = x + dx;
        const ny = y + dy;
        if (nx < 0 || nx >= COLS || ny < 0 || ny >= ROWS) continue;
        if (isDark && !inOwnHalf(ny, moveSide)) continue;
        if (board[(y + (dy >> 1)) * COLS + (x + (dx >> 1))] !== null) continue;
        const to = ny * COLS + nx;
        const target = board[to];
        if (!target || target.dark || target.color !== moveSide) {
          mob++;
          if (to === oppKingIdx) threatensKing = 1;
        }
      }
    } else if (pType === 'A') {
      for (let i = 0; i < 4; i++) {
        const nx = x + DIAG_1[i][0];
        const ny = y + DIAG_1[i][1];
        if (nx < 0 || nx >= COLS || ny < 0 || ny >= ROWS) continue;
        if (isDark && !inPalace(nx, ny, moveSide)) continue;
        const to = ny * COLS + nx;
        const target = board[to];
        if (!target || target.dark || target.color !== moveSide) {
          mob++;
          if (to === oppKingIdx) threatensKing = 1;
        }
      }
    } else if (pType === 'P') {
      const fy = moveSide === RED ? y - 1 : y + 1;
      if (fy >= 0 && fy < ROWS) {
        const to = fy * COLS + x;
        const target = board[to];
        if (!target || target.dark || target.color !== moveSide) {
          mob++;
          if (to === oppKingIdx) threatensKing = 1;
        }
      }
      if (!isDark && hasCrossedRiver(y, moveSide)) {
        if (x > 0) {
          const toL = y * COLS + (x - 1);
          const targetL = board[toL];
          if (!targetL || targetL.dark || targetL.color !== moveSide) {
            mob++;
            if (toL === oppKingIdx) threatensKing = 1;
          }
        }
        if (x < COLS - 1) {
          const toR = y * COLS + (x + 1);
          const targetR = board[toR];
          if (!targetR || targetR.dark || targetR.color !== moveSide) {
            mob++;
            if (toR === oppKingIdx) threatensKing = 1;
          }
        }
      }
    } else if (pType === 'K') {
      for (let i = 0; i < 4; i++) {
        const nx = x + ORTHO_DIRS[i][0];
        const ny = y + ORTHO_DIRS[i][1];
        if (!inPalace(nx, ny, moveSide)) continue;
        const to = ny * COLS + nx;
        const target = board[to];
        if (!target || target.dark || target.color !== moveSide) {
          mob++;
          if (to === oppKingIdx) threatensKing = 1;
        }
      }
      // 飞将检测
      const dirY = moveSide === RED ? -1 : 1;
      let scanY = y + dirY;
      while (scanY >= 0 && scanY < ROWS) {
        const scanIdx = scanY * COLS + x;
        const blocker = board[scanIdx];
        if (blocker) {
          if (!blocker.dark && blocker.type === 'K' && blocker.color !== moveSide) {
            mob++;
            if (scanIdx === oppKingIdx) threatensKing = 1;
          }
          break;
        }
        scanY += dirY;
      }
    }

    return mob | (threatensKing << 16);
  }

  /**
   * 零分配统计整盘单方机动性与是否直接威胁对方将帅。
   * 返回对象：{ openMob（明子非将帅机动性）, totalMob（含暗子与将帅总步数，用于困毙判定）, threatensKing }
   * 注：暗子与将帅不计入机动性加分，避免 AI 为“刷暗子/将帅步数”而拒绝翻子或反复晃将。
   */
  function scanSideActivity(board, moveSide, oppKingIdx) {
    let openMob = 0;
    let totalMob = 0;
    let threatensKing = false;

    for (let from = 0; from < BOARD_SIZE; from++) {
      const piece = board[from];
      if (!piece || piece.color !== moveSide) continue;
      const isDark = piece.dark;
      const pType = isDark ? (piece.positionType || piece.type) : piece.type;
      const res = scanSinglePiece(board, from, pType, moveSide, isDark, oppKingIdx);
      const m = res & 0xffff;
      totalMob += m;
      if (!isDark && pType !== 'K') {
        openMob += m;
      }
      if ((res >>> 16) !== 0) threatensKing = true;
    }

    return { openMob: openMob, totalMob: totalMob, threatensKing: threatensKing };
  }

  /**
   * 汇总评估分（将子力、机动性、困毙与将帅安全整合为单一方视角得分）
   */
  function combineEval(
    baseSideScore,
    turn,
    evalSide,
    oppSide,
    myTotalMob,
    oppTotalMob,
    myOpenMob,
    oppOpenMob,
    sideThreatensOppKing,
    oppThreatensMyKing
  ) {
    if (turn === evalSide && myTotalMob === 0) return -NO_MOVES_SCORE;
    if (turn === oppSide && oppTotalMob === 0) return NO_MOVES_SCORE;

    let score = baseSideScore + (myOpenMob - oppOpenMob) * 3;

    // 将帅安全：轮到谁走且可直接吃掉对方将帅，施加大额奖惩
    if (turn === oppSide && oppThreatensMyKing) {
      score -= 45000;
    } else if (turn === evalSide && sideThreatensOppKing) {
      score += 45000;
    } else {
      if (oppThreatensMyKing) score -= 220;
      if (sideThreatensOppKing) score += 220;
    }

    return score;
  }

  /**
   * 核心局面评估函数（仅读取公开棋盘与剩余暗子池）。
   */
  function evaluateBoard(board, pool, turn, evalSide) {
    const oppSide = evalSide === RED ? BLACK : RED;

    let redKingIdx = -1;
    let blackKingIdx = -1;
    for (let i = 0; i < BOARD_SIZE; i++) {
      const p = board[i];
      if (p && !p.dark && p.type === 'K') {
        if (p.color === RED) redKingIdx = i;
        else blackKingIdx = i;
      }
    }

    const myKingIdx = evalSide === RED ? redKingIdx : blackKingIdx;
    const oppKingIdx = evalSide === RED ? blackKingIdx : redKingIdx;

    if (myKingIdx === -1 && oppKingIdx === -1) return 0;
    if (myKingIdx === -1) return -KING_WIN_SCORE;
    if (oppKingIdx === -1) return KING_WIN_SCORE;

    const totalPool = poolTotalCount(pool);
    let darkNetRed = 0;
    if (totalPool > 0) {
      const redPoolVal =
        pool.red.R * PIECE_VALUE.R +
        pool.red.H * PIECE_VALUE.H +
        pool.red.C * PIECE_VALUE.C +
        pool.red.A * PIECE_VALUE.A +
        pool.red.E * PIECE_VALUE.E +
        pool.red.P * DARK_PAWN_VALUE;
      const blackPoolVal =
        pool.black.R * PIECE_VALUE.R +
        pool.black.H * PIECE_VALUE.H +
        pool.black.C * PIECE_VALUE.C +
        pool.black.A * PIECE_VALUE.A +
        pool.black.E * PIECE_VALUE.E +
        pool.black.P * DARK_PAWN_VALUE;
      darkNetRed = (redPoolVal - blackPoolVal) / totalPool;
    }

    const redKingX = redKingIdx % COLS;
    const redKingY = (redKingIdx - redKingX) / COLS;
    const blackKingX = blackKingIdx % COLS;
    const blackKingY = (blackKingIdx - blackKingX) / COLS;

    // 将帅守底线安全分（避免开局无故出将晃动堵死己方双士）
    let redScore = 0;
    if (redKingY === 9) redScore += redKingX === 4 ? 15 : 8;
    if (blackKingY === 0) redScore -= blackKingX === 4 ? 15 : 8;

    for (let i = 0; i < BOARD_SIZE; i++) {
      const p = board[i];
      if (!p) continue;
      if (p.dark) {
        redScore += darkNetRed;
        continue;
      }
      if (p.type === 'K') continue;
      const x = i % COLS;
      const y = (i - x) / COLS;
      const ps = singleOpenPieceScore(p.type, p.color, x, y, redKingX, redKingY, blackKingX, blackKingY);
      if (p.color === RED) redScore += ps;
      else redScore -= ps;
    }

    const baseSideScore = evalSide === RED ? redScore : -redScore;
    const myAct = scanSideActivity(board, evalSide, oppKingIdx);
    const oppAct = scanSideActivity(board, oppSide, myKingIdx);

    return combineEval(
      baseSideScore,
      turn,
      evalSide,
      oppSide,
      myAct.totalMob,
      oppAct.totalMob,
      myAct.openMob,
      oppAct.openMob,
      myAct.threatensKing,
      oppAct.threatensKing
    );
  }

  /**
   * 叶节点（depth === 1）翻子步的高速精确期望评估：
   * 仅扫描一次不变棋盘，随后枚举剩余暗子池里全部不同（颜色，棋种）组合，
   * 对每种翻开结果增量计算子力、暗子期望池变化、该翻开子的机动性与吃将威胁，按个数加权平均。
   */
  function evaluateLeafFlip(board, pool, from, to, moveSide) {
    const oppSide = moveSide === RED ? BLACK : RED;
    const mover = board[from];
    const target = board[to];

    board[from] = null;
    board[to] = DUMMY_BLOCKER;

    let redKingIdx = -1;
    let blackKingIdx = -1;
    for (let i = 0; i < BOARD_SIZE; i++) {
      const p = board[i];
      if (p && !p.dark && p.type === 'K') {
        if (p.color === RED) redKingIdx = i;
        else blackKingIdx = i;
      }
    }

    const myKingIdx = moveSide === RED ? redKingIdx : blackKingIdx;
    const oppKingIdx = moveSide === RED ? blackKingIdx : redKingIdx;

    if (myKingIdx === -1 || oppKingIdx === -1) {
      board[from] = mover;
      board[to] = target;
      if (myKingIdx === -1 && oppKingIdx === -1) return 0;
      return myKingIdx === -1 ? -KING_WIN_SCORE : KING_WIN_SCORE;
    }

    const redKingX = redKingIdx % COLS;
    const redKingY = (redKingIdx - redKingX) / COLS;
    const blackKingX = blackKingIdx % COLS;
    const blackKingY = (blackKingIdx - blackKingX) / COLS;

    // 一次扫描其余 88 格的静态明子分与暗子个数（含将帅守底线安全分）
    let baseRedOpenScore = 0;
    if (redKingY === 9) baseRedOpenScore += redKingX === 4 ? 15 : 8;
    if (blackKingY === 0) baseRedOpenScore -= blackKingX === 4 ? 15 : 8;
    let darkCount = 0;
    for (let i = 0; i < BOARD_SIZE; i++) {
      if (i === to) continue;
      const p = board[i];
      if (!p) continue;
      if (p.dark) {
        darkCount++;
      } else if (p.type !== 'K') {
        const x = i % COLS;
        const y = (i - x) / COLS;
        const ps = singleOpenPieceScore(p.type, p.color, x, y, redKingX, redKingY, blackKingX, blackKingY);
        if (p.color === RED) baseRedOpenScore += ps;
        else baseRedOpenScore -= ps;
      }
    }

    // 一次扫描其余棋子的机动性与吃将威胁（占位子已正确模拟射线遮挡与炮架）
    const baseMyAct = scanSideActivity(board, moveSide, oppKingIdx);
    const baseOppAct = scanSideActivity(board, oppSide, myKingIdx);

    const totalPool = poolTotalCount(pool);
    if (totalPool <= 0) {
      board[from] = mover;
      board[to] = target;
      const baseSideScore = moveSide === RED ? baseRedOpenScore : -baseRedOpenScore;
      return combineEval(
        baseSideScore,
        oppSide,
        moveSide,
        oppSide,
        baseMyAct.totalMob,
        baseOppAct.totalMob,
        baseMyAct.openMob,
        baseOppAct.openMob,
        baseMyAct.threatensKing,
        baseOppAct.threatensKing
      );
    }

    const redPoolVal =
      pool.red.R * PIECE_VALUE.R +
      pool.red.H * PIECE_VALUE.H +
      pool.red.C * PIECE_VALUE.C +
      pool.red.A * PIECE_VALUE.A +
      pool.red.E * PIECE_VALUE.E +
      pool.red.P * DARK_PAWN_VALUE;
    const blackPoolVal =
      pool.black.R * PIECE_VALUE.R +
      pool.black.H * PIECE_VALUE.H +
      pool.black.C * PIECE_VALUE.C +
      pool.black.A * PIECE_VALUE.A +
      pool.black.E * PIECE_VALUE.E +
      pool.black.P * DARK_PAWN_VALUE;

    const tx = to % COLS;
    const ty = (to - tx) / COLS;
    const remainingPoolAfter = totalPool - 1;

    let weightedSum = 0;

    for (let i = 0; i < OUTCOME_ORDER.length; i++) {
      const o = OUTCOME_ORDER[i];
      const count = pool[o.color][o.type];
      if (count <= 0) continue;

      const c = o.color;
      const t = o.type;

      // 1. 翻出子自身的子力与位置分
      const revealedScore = singleOpenPieceScore(t, c, tx, ty, redKingX, redKingY, blackKingX, blackKingY);
      let outcomeRedScore = baseRedOpenScore + (c === RED ? revealedScore : -revealedScore);

      // 2. 剩余暗子池扣减该子后的剩余暗子期望值
      if (remainingPoolAfter > 0 && darkCount > 0) {
        const dpv = darkPoolPieceVal(t);
        const rpv = c === RED ? redPoolVal - dpv : redPoolVal;
        const bpv = c === BLACK ? blackPoolVal - dpv : blackPoolVal;
        outcomeRedScore += darkCount * ((rpv - bpv) / remainingPoolAfter);
      }

      // 3. 翻出子自身的机动性与吃将威胁（翻出子必为非将帅明子）
      const pieceTargetKing = c === RED ? blackKingIdx : redKingIdx;
      const pScan = scanSinglePiece(board, to, t, c, false, pieceTargetKing);
      const pMob = pScan & 0xffff;
      const pThreatens = (pScan >>> 16) !== 0;

      const myTotalMob = c === moveSide ? baseMyAct.totalMob + pMob : baseMyAct.totalMob;
      const oppTotalMob = c === oppSide ? baseOppAct.totalMob + pMob : baseOppAct.totalMob;
      const myOpenMob = c === moveSide ? baseMyAct.openMob + pMob : baseMyAct.openMob;
      const oppOpenMob = c === oppSide ? baseOppAct.openMob + pMob : baseOppAct.openMob;
      const sideThreatensOpp = baseMyAct.threatensKing || (c === moveSide && pThreatens);
      const oppThreatensMy = baseOppAct.threatensKing || (c === oppSide && pThreatens);

      const sideScore = moveSide === RED ? outcomeRedScore : -outcomeRedScore;
      const outcomeVal = combineEval(
        sideScore,
        oppSide,
        moveSide,
        oppSide,
        myTotalMob,
        oppTotalMob,
        myOpenMob,
        oppOpenMob,
        sideThreatensOpp,
        oppThreatensMy
      );

      weightedSum += (count / totalPool) * outcomeVal;
    }

    board[from] = mover;
    board[to] = target;
    return weightedSum;
  }

  /**
   * 导出给测试与外部使用的局面评估函数。
   * 仅使用公开局面和 remainingPool(state)，绝不读取 hidden。
   */
  function evaluate(state, side) {
    const evalSide = side || state.turn;
    const cleanBoard = sanitizeBoard(state.board);
    const pool = Engine.remainingPool(state);
    return evaluateBoard(cleanBoard, pool, state.turn, evalSide);
  }

  /**
   * 内部快速走法生成（返回带排序分的走法列表），仅使用公开棋盘信息。
   */
  function generateOrderedMoves(board, moveSide) {
    const moves = [];
    const oppSide = moveSide === RED ? BLACK : RED;

    const addMove = function (from, to, isFlip, pType) {
      const target = board[to];
      let order = 0;
      let isKingCap = false;

      if (target) {
        if (!target.dark && target.type === 'K' && target.color === oppSide) {
          order = 1000000;
          isKingCap = true;
        } else if (!target.dark) {
          // MVV-LVA：优先吃高价值明子
          const capVal = PIECE_VALUE[target.type] || 100;
          const atkVal = PIECE_VALUE[pType] || 100;
          order = 20000 + capVal * 10 - atkVal;
        } else {
          // 吃暗子：优先吃对方半场的暗子
          order = target.color !== moveSide ? 6000 : 1500;
        }
      } else if (isFlip) {
        order = pType === 'R' ? 3500 : pType === 'C' ? 3200 : pType === 'H' ? 3000 : 2500;
      } else {
        order = 500;
      }

      moves.push({
        from: from,
        to: to,
        isFlip: isFlip,
        isKingCap: isKingCap,
        order: order,
      });
    };

    for (let from = 0; from < BOARD_SIZE; from++) {
      const piece = board[from];
      if (!piece || piece.color !== moveSide) continue;

      const x = from % COLS;
      const y = (from - x) / COLS;
      const isDark = piece.dark;
      const pType = isDark ? (piece.positionType || piece.type) : piece.type;

      if (pType === 'R') {
        for (let d = 0; d < 4; d++) {
          const dx = ORTHO_DIRS[d][0];
          const dy = ORTHO_DIRS[d][1];
          let nx = x + dx;
          let ny = y + dy;
          while (nx >= 0 && nx < COLS && ny >= 0 && ny < ROWS) {
            const to = ny * COLS + nx;
            const target = board[to];
            if (!target) {
              addMove(from, to, isDark, pType);
            } else {
              if (target.dark || target.color !== moveSide) {
                addMove(from, to, isDark, pType);
              }
              break;
            }
            nx += dx;
            ny += dy;
          }
        }
      } else if (pType === 'C') {
        for (let d = 0; d < 4; d++) {
          const dx = ORTHO_DIRS[d][0];
          const dy = ORTHO_DIRS[d][1];
          let nx = x + dx;
          let ny = y + dy;
          let jumped = false;
          while (nx >= 0 && nx < COLS && ny >= 0 && ny < ROWS) {
            const to = ny * COLS + nx;
            const target = board[to];
            if (!jumped) {
              if (!target) {
                addMove(from, to, isDark, pType);
              } else {
                jumped = true;
              }
            } else if (target) {
              if (target.dark || target.color !== moveSide) {
                addMove(from, to, isDark, pType);
              }
              break;
            }
            nx += dx;
            ny += dy;
          }
        }
      } else if (pType === 'H') {
        for (let i = 0; i < 8; i++) {
          const s = HORSE_STEPS[i];
          const nx = x + s[2];
          const ny = y + s[3];
          if (nx < 0 || nx >= COLS || ny < 0 || ny >= ROWS) continue;
          if (board[(y + s[1]) * COLS + (x + s[0])] !== null) continue;
          const to = ny * COLS + nx;
          const target = board[to];
          if (!target || target.dark || target.color !== moveSide) {
            addMove(from, to, isDark, pType);
          }
        }
      } else if (pType === 'E') {
        for (let i = 0; i < 4; i++) {
          const dx = DIAG_2[i][0];
          const dy = DIAG_2[i][1];
          const nx = x + dx;
          const ny = y + dy;
          if (nx < 0 || nx >= COLS || ny < 0 || ny >= ROWS) continue;
          if (isDark && !inOwnHalf(ny, moveSide)) continue;
          if (board[(y + (dy >> 1)) * COLS + (x + (dx >> 1))] !== null) continue;
          const to = ny * COLS + nx;
          const target = board[to];
          if (!target || target.dark || target.color !== moveSide) {
            addMove(from, to, isDark, pType);
          }
        }
      } else if (pType === 'A') {
        for (let i = 0; i < 4; i++) {
          const nx = x + DIAG_1[i][0];
          const ny = y + DIAG_1[i][1];
          if (nx < 0 || nx >= COLS || ny < 0 || ny >= ROWS) continue;
          if (isDark && !inPalace(nx, ny, moveSide)) continue;
          const to = ny * COLS + nx;
          const target = board[to];
          if (!target || target.dark || target.color !== moveSide) {
            addMove(from, to, isDark, pType);
          }
        }
      } else if (pType === 'P') {
        const fy = moveSide === RED ? y - 1 : y + 1;
        if (fy >= 0 && fy < ROWS) {
          const to = fy * COLS + x;
          const target = board[to];
          if (!target || target.dark || target.color !== moveSide) {
            addMove(from, to, isDark, pType);
          }
        }
        if (!isDark && hasCrossedRiver(y, moveSide)) {
          if (x > 0) {
            const toL = y * COLS + (x - 1);
            const targetL = board[toL];
            if (!targetL || targetL.dark || targetL.color !== moveSide) {
              addMove(from, toL, false, pType);
            }
          }
          if (x < COLS - 1) {
            const toR = y * COLS + (x + 1);
            const targetR = board[toR];
            if (!targetR || targetR.dark || targetR.color !== moveSide) {
              addMove(from, toR, false, pType);
            }
          }
        }
      } else if (pType === 'K') {
        for (let i = 0; i < 4; i++) {
          const nx = x + ORTHO_DIRS[i][0];
          const ny = y + ORTHO_DIRS[i][1];
          if (!inPalace(nx, ny, moveSide)) continue;
          const to = ny * COLS + nx;
          const target = board[to];
          if (!target || target.dark || target.color !== moveSide) {
            addMove(from, to, false, pType);
          }
        }
        const dirY = moveSide === RED ? -1 : 1;
        let scanY = y + dirY;
        while (scanY >= 0 && scanY < ROWS) {
          const scanIdx = scanY * COLS + x;
          const blocker = board[scanIdx];
          if (blocker) {
            if (!blocker.dark && blocker.type === 'K' && blocker.color !== moveSide) {
              addMove(from, scanIdx, false, pType);
            }
            break;
          }
          scanY += dirY;
        }
      }
    }

    moves.sort(function (a, b) {
      return b.order - a.order;
    });
    return moves;
  }

  /**
   * 评估单步走法在给定深度下的得分（从 moveSide 视角）：
   * - 非翻子步直接下探 alpha-beta；走入重复局面时按局面优劣给和棋打分（厌和因子），
   *   若构成长将判负则按判负处理
   * - 翻子步按剩余暗子池的（颜色 × 棋种）加权期望求平均；
   *   - depth === 1 或已在翻子分支内部再次遇翻子（防止 12×12=144 组合爆炸）：
   *     使用高速增量期望评估（仍完整枚举剩余池全部组合加权平均）
   *   - 首次翻子且 depth >= 2：对每种翻开结果递归下探 alpha-beta，并应用 Star1 剪枝
   * - 本函数维护 ctx.hash（增量 Zobrist 哈希）：所有落子/吃子/翻子/轮走方变化都同步更新，
   *   并在所有返回路径上还原；chooseMove 结束时校验哈希与从头计算一致
   */
  function scoreMove(board, pool, moveSide, move, depth, alpha, beta, ctx, rootPosCounts, inChance, rootPosHistory, rootCheckFlags, rootPlies) {
    if (ctx.aborted) return 0;

    // 先吃后翻：只要直接吃到对方将帅即立胜，无需展开翻子结果
    if (move.isKingCap) {
      ctx.nodes++;
      return KING_WIN_SCORE + depth;
    }

    const oppSide = moveSide === RED ? BLACK : RED;
    const from = move.from;
    const to = move.to;
    const mover = board[from];
    const target = board[to];
    const moverCode = pieceHashCode(mover);

    if (!move.isFlip) {
      // ---- 非翻子步：着法 + 哈希维护（单出口，保证还原）----
      ctx.hash ^= ZOBRIST_PIECE[from][moverCode];
      if (target) ctx.hash ^= ZOBRIST_PIECE[to][pieceHashCode(target)];
      ctx.hash ^= ZOBRIST_PIECE[to][moverCode];
      ctx.hash ^= ZOBRIST_SIDE;
      board[from] = null;
      board[to] = mover;

      let result;
      // 检查是否走入重复局面（仅安静非吃子步可能重复；吃子改变棋盘，不会重复）
      if (!target && rootPosCounts) {
        const key = Engine.positionKey(board, oppSide, pool);
        const seen = rootPosCounts[key] || 0;
        if (seen >= 2) {
          // 走完这步该局面将出现第 3 次：先判是否长将判负，再按局面优劣给和棋打分
          const oppKingIdx = findKingIdx(board, oppSide);
          const givesCheck =
            oppKingIdx >= 0 && scanSideActivity(board, moveSide, oppKingIdx).threatensKing;
          if (
            givesCheck &&
            isLongCheckLoss(rootPosHistory, rootCheckFlags, rootPlies, moveSide, key)
          ) {
            result = -NO_MOVES_SCORE; // 长将判负
          } else {
            result = repetitionDrawScore(board, pool, oppSide, moveSide);
          }
        } else {
          let val;
          if (depth <= 1) {
            ctx.nodes++;
            val = evaluateBoard(board, pool, oppSide, moveSide);
          } else {
            val = -negamax(board, pool, oppSide, depth - 1, -beta, -alpha, ctx, inChance);
          }
          // 出现第 2 次：轻度厌和惩罚，避免无意义晃子
          result = val + (seen >= 1 ? -15 : 0);
        }
      } else {
        let val;
        if (depth <= 1) {
          ctx.nodes++;
          val = evaluateBoard(board, pool, oppSide, moveSide);
        } else {
          val = -negamax(board, pool, oppSide, depth - 1, -beta, -alpha, ctx, inChance);
        }
        result = val;
      }

      // 还原棋盘与哈希
      ctx.hash ^= ZOBRIST_SIDE;
      ctx.hash ^= ZOBRIST_PIECE[to][moverCode];
      if (target) ctx.hash ^= ZOBRIST_PIECE[to][pieceHashCode(target)];
      ctx.hash ^= ZOBRIST_PIECE[from][moverCode];
      board[from] = mover;
      board[to] = target;
      return result;
    }

    // ---- 翻子步 ----
    // 叶层翻子步，或已处于翻子期望分支内的二次翻子，或浅层翻子：
    // 单次扫描底板 + 枚举剩余池全部（颜色×棋种）组合精确加权平均，避免 12×12 爆炸。
    // 只有根部附近（depth >= 5）的首次翻子才对每种翻开结果递归下探——翻子分支是指数级
    // 成本，浅层用高速期望评估已足够，深层递归只在根部做一次。
    if (depth < 5 || inChance) {
      ctx.nodes++;
      return evaluateLeafFlip(board, pool, from, to, moveSide);
    }

    // 内部层翻子步：对剩余池每种（颜色，棋种）递归下探并加权平均（Star1 剪枝）
    const total = poolTotalCount(pool);
    if (total <= 0) {
      ctx.nodes++;
      return evaluateBoard(board, pool, oppSide, moveSide);
    }

    // 哈希：移出 from 的暗子、移出 to 的目标子（被吃掉）、轮走方翻转。
    // 每种翻开结果再单独处理 to 格的翻出子与暗子池扣减；循环结束统一还原。
    ctx.hash ^= ZOBRIST_PIECE[from][moverCode];
    if (target) ctx.hash ^= ZOBRIST_PIECE[to][pieceHashCode(target)];
    ctx.hash ^= ZOBRIST_SIDE;
    board[from] = null;

    let weightedSum = 0;
    let remaining = total;

    for (let i = 0; i < OUTCOME_ORDER.length; i++) {
      if (ctx.nodes >= ctx.maxNodes || ((ctx.nodes & 511) === 0 && Date.now() >= ctx.deadline)) {
        ctx.aborted = true;
        break;
      }

      const o = OUTCOME_ORDER[i];
      const count = pool[o.color][o.type];
      if (count <= 0) continue;

      const w = count / total;
      remaining -= count;
      const remWeight = remaining / total;

      // 放置翻出子 + 暗子池扣减（哈希同步更新）
      const revealedCode = pieceHashCode(OPEN_PIECE[o.color][o.type]);
      const poolTypeIdx = POOL_CODE_TYPES.indexOf(o.type);
      ctx.hash ^= ZOBRIST_PIECE[to][revealedCode];
      ctx.hash ^= ZOBRIST_POOL[o.color][poolTypeIdx][count] ^ ZOBRIST_POOL[o.color][poolTypeIdx][count - 1];
      board[to] = OPEN_PIECE[o.color][o.type];
      pool[o.color][o.type] = count - 1;

      const cAlpha = Math.max(-VMAX, (alpha - weightedSum - remWeight * VMAX) / w);
      const cBeta = Math.min(VMAX, (beta - weightedSum + remWeight * VMAX) / w);
      if (cAlpha >= cBeta) {
        // 还原本轮：池与 to 格
        pool[o.color][o.type] = count;
        ctx.hash ^= ZOBRIST_POOL[o.color][poolTypeIdx][count - 1] ^ ZOBRIST_POOL[o.color][poolTypeIdx][count];
        ctx.hash ^= ZOBRIST_PIECE[to][revealedCode];
        weightedSum = weightedSum + w * cAlpha >= beta ? beta : alpha;
        break;
      }

      const childVal = -negamax(board, pool, oppSide, depth - 1, -cBeta, -cAlpha, ctx, true);

      // 还原本轮：池与 to 格
      pool[o.color][o.type] = count;
      ctx.hash ^= ZOBRIST_POOL[o.color][poolTypeIdx][count - 1] ^ ZOBRIST_POOL[o.color][poolTypeIdx][count];
      ctx.hash ^= ZOBRIST_PIECE[to][revealedCode];

      if (ctx.aborted) break;

      weightedSum += w * childVal;

      if (weightedSum + remWeight * VMAX <= alpha) {
        weightedSum = alpha;
        break;
      }
      if (weightedSum - remWeight * VMAX >= beta) {
        weightedSum = beta;
        break;
      }
    }

    // 统一还原：轮走方、to 格目标子、from 的暗子
    ctx.hash ^= ZOBRIST_SIDE;
    if (target) ctx.hash ^= ZOBRIST_PIECE[to][pieceHashCode(target)];
    ctx.hash ^= ZOBRIST_PIECE[from][moverCode];
    board[from] = mover;
    board[to] = target;
    return weightedSum;
  }

  /**
   * Negamax + Alpha-Beta 主搜索（带置换表与搜索路径重复检测）。
   * - 置换表：按 ctx.hash（公开局面 + 剩余暗子池 + 轮走方）查找/存储，含深度与上下界标志；
   *   直接因路径重复返回的节点不存入置换表（其值依赖搜索路径）。
   * - 搜索路径重复：当前局面与祖先局面相同（同一搜索线内重复），按局面优劣给和棋打分。
   * - 置换表值的路径依赖是近似处理：深层重复带来的打分偏差有界（±300 以内），可接受。
   */
  function negamax(board, pool, moveSide, depth, alpha, beta, ctx, inChance) {
    if (ctx.aborted) return 0;
    if (ctx.nodes >= ctx.maxNodes || ((ctx.nodes & 511) === 0 && Date.now() >= ctx.deadline)) {
      ctx.aborted = true;
      return 0;
    }

    // 搜索路径上的重复局面：先按循环内是否每步将军分类——长将判负（判负方大负分），
    // 普通重复才按局面优劣给和棋打分（厌和因子）；不存入置换表（其值依赖搜索路径）。
    // negamax 的 moveSide 是本节点轮走方，上一手由对方走出。
    // 注意：这里只处理“长将判负”，长捉仍判和（与引擎 classifyRepetition 一致）。
    if (ctx.pathSet.has(ctx.hash)) {
      let firstIdx = -1;
      for (let i = 0; i < ctx.pathStack.length; i++) {
        if (ctx.pathStack[i].hash === ctx.hash) {
          firstIdx = i;
          break;
        }
      }
      if (firstIdx >= 0) {
        const myKingIdx = findKingIdx(board, moveSide);
        const oppSide = moveSide === RED ? BLACK : RED;
        const currentGaveCheck =
          myKingIdx >= 0 && scanSideActivity(board, oppSide, myKingIdx).threatensKing;
        const cls = classifyPathCycle(ctx.pathStack, firstIdx, currentGaveCheck);
        if (cls.kind === 'long-check') {
          // 长将方判负：轮走方是将死循环的将军方则大负分，否则大正分（对方判负）
          return cls.loser === moveSide ? -NO_MOVES_SCORE : NO_MOVES_SCORE;
        }
      }
      return repetitionDrawScore(board, pool, moveSide, moveSide === RED ? BLACK : RED);
    }

    // 置换表查找
    const ttEntry = ctx.tt.get(ctx.hash);
    let ttBestMove = null;
    if (ttEntry && ttEntry.depth >= depth) {
      ttBestMove = ttEntry.bestMove;
      if (ttEntry.flag === 0) return ttEntry.value; // 精确值
      if (ttEntry.flag === 1) alpha = Math.max(alpha, ttEntry.value); // 下界
      else if (ttEntry.flag === 2) beta = Math.min(beta, ttEntry.value); // 上界
      if (alpha >= beta) return ttEntry.value;
    }

    if (depth <= 0) {
      ctx.nodes++;
      return evaluateBoard(board, pool, moveSide, moveSide);
    }

    const moves = generateOrderedMoves(board, moveSide);
    if (moves.length === 0) {
      ctx.nodes++;
      return -NO_MOVES_SCORE - depth;
    }

    // 第一步若可直接吃将则直接返回胜分
    if (moves[0].isKingCap) {
      ctx.nodes++;
      return KING_WIN_SCORE + depth;
    }

    // 置换表最佳着法优先
    if (ttBestMove) {
      for (let i = 1; i < moves.length; i++) {
        if (moves[i].from === ttBestMove.from && moves[i].to === ttBestMove.to) {
          const tmp = moves[0];
          moves[0] = moves[i];
          moves[i] = tmp;
          break;
        }
      }
    }

    const alphaOrig = alpha;
    const betaOrig = beta;
    // 入路径栈：记录本节点哈希、走到本局面的一步是否将军、轮走方（供后代检测长将）。
    // “走到本局面的一步是否将军”等价于本节点轮走方的将帅当前是否被将军。
    const myKingIdxPush = findKingIdx(board, moveSide);
    const oppSidePush = moveSide === RED ? BLACK : RED;
    const gaveCheckPush =
      myKingIdxPush >= 0 && scanSideActivity(board, oppSidePush, myKingIdxPush).threatensKing;
    ctx.pathSet.add(ctx.hash);
    ctx.pathStack.push({ hash: ctx.hash, gaveCheck: gaveCheckPush, sideToMove: moveSide });

    let best = -INF;
    let bestMove = null;
    let curAlpha = alpha;
    let finished = true;

    for (let i = 0; i < moves.length; i++) {
      const val = scoreMove(board, pool, moveSide, moves[i], depth, curAlpha, beta, ctx, null, inChance);
      if (ctx.aborted) {
        finished = false;
        break;
      }

      if (val > best) {
        best = val;
        bestMove = moves[i];
        if (best > curAlpha) {
          curAlpha = best;
          if (curAlpha >= beta) {
            break;
          }
        }
      }
    }

    ctx.pathSet.delete(ctx.hash);
    ctx.pathStack.pop();

    if (!finished || ctx.aborted) return best;

    // 置换表存储（仅存完整搜完的节点）
    if (ctx.tt.size < TT_MAX_ENTRIES) {
      let flag;
      if (best <= alphaOrig) flag = 2; // 上界（fail-low）
      else if (best >= betaOrig) flag = 1; // 下界（fail-high）
      else flag = 0; // 精确值
      ctx.tt.set(ctx.hash, { depth: depth, value: best, flag: flag, bestMove: bestMove });
    }
    return best;
  }

  /**
   * 为指定一方选择合法走法。
   * @param {Object} state 当前局面
   * @param {string} [side] 行棋方（默认 state.turn）
   * @param {number} [level] 难度档位 1 / 2 / 3（默认 2）
   * @returns {Object|null} 引擎格式的合法走法对象，无合法步时返回 null
   */
  function chooseMove(state, side, level) {
    const moveSide = side || state.turn;
    const lv = level === 1 || level === 2 || level === 3 ? level : 2;

    // 通过引擎生成标准合法走法，确保返回值 100% 合法且格式一致
    const engineMoves = Engine.legalMoves(state, moveSide);
    if (engineMoves.length === 0) return null;
    if (engineMoves.length === 1) return engineMoves[0];

    // 若可直接吃掉对方将帅，立即走之
    for (let i = 0; i < engineMoves.length; i++) {
      const em = engineMoves[i];
      if (em.capture && !em.capture.dark && em.capture.type === 'K') {
        return em;
      }
    }

    // 建立已剥离 hidden 的私有工作棋盘与剩余暗子池副本
    const workBoard = sanitizeBoard(state.board);
    const workPool = clonePool(Engine.remainingPool(state));

    // 建立 (from, to) -> 标准走法映射表
    const moveMap = new Map();
    for (let i = 0; i < engineMoves.length; i++) {
      const em = engineMoves[i];
      moveMap.set(em.from * BOARD_SIZE + em.to, em);
    }

    const rootMoves = generateOrderedMoves(workBoard, moveSide);
    const maxDepth = lv === 1 ? 1 : lv === 2 ? 3 : 5;
    const noiseRange = lv === 1 ? 150 : lv === 2 ? 20 : 0;
    const maxNodes = lv === 3 ? 3000000 : lv === 2 ? 500000 : 10000;
    const timeBudgetMs = lv === 3 ? 1500 : lv === 2 ? 1200 : 800;

    const rootHash = computeHash(workBoard, workPool, moveSide);
    const ctx = {
      nodes: 0,
      maxNodes: maxNodes,
      deadline: Date.now() + timeBudgetMs,
      aborted: false,
      hash: rootHash,
      tt: new Map(),
      pathSet: new Set([rootHash]),
      pathStack: [{ hash: rootHash, gaveCheck: false, sideToMove: moveSide }],
    };

    const rootPosCounts = state.positionCounts || null;
    const rootPosHistory = state.positionHistory || null;
    const rootCheckFlags = state.checkFlags || null;
    const rootPlies = typeof state.plies === 'number' ? state.plies : 0;

    let bestEngineMove = moveMap.get(rootMoves[0].from * BOARD_SIZE + rootMoves[0].to) || engineMoves[0];
    let lastCompletedScores = null;
    let lastCompletedDepth = 0;

    for (let depth = 1; depth <= maxDepth; depth++) {
      const isFinalWithNoise = depth === maxDepth && noiseRange > 0;
      const iterScores = new Array(rootMoves.length);
      let iterBestScore = -INF;
      let iterBestIdx = 0;
      let completedCount = 0;

      for (let i = 0; i < rootMoves.length; i++) {
        let alpha = -INF;
        if (iterBestScore > -INF) {
          alpha = isFinalWithNoise ? iterBestScore - noiseRange - 1 : iterBestScore;
        }
        const val = scoreMove(
          workBoard,
          workPool,
          moveSide,
          rootMoves[i],
          depth,
          alpha,
          INF,
          ctx,
          rootPosCounts,
          false,
          rootPosHistory,
          rootCheckFlags,
          rootPlies
        );

        if (ctx.aborted) break;

        iterScores[i] = val;
        completedCount++;

        if (val > iterBestScore) {
          iterBestScore = val;
          iterBestIdx = i;
        }
      }

      if (!ctx.aborted) {
        lastCompletedScores = iterScores;
        lastCompletedDepth = depth;
        const chosen = rootMoves[iterBestIdx];
        bestEngineMove = moveMap.get(chosen.from * BOARD_SIZE + chosen.to) || engineMoves[0];

        // 为下一深度按本层分值降序重排根走法，提升 alpha-beta 剪枝效率
        if (depth < maxDepth) {
          for (let i = 0; i < rootMoves.length; i++) {
            rootMoves[i].order = iterScores[i];
          }
          rootMoves.sort(function (a, b) {
            return b.order - a.order;
          });
        }
      } else {
        // 3 级超时或触达 20 万节点上限：
        // 若已完整搜完包含上一层最优步（index 0）在内的若干根走法，取本层已搜完中的最优
        if (completedCount >= 1 && noiseRange === 0) {
          const chosen = rootMoves[iterBestIdx];
          bestEngineMove = moveMap.get(chosen.from * BOARD_SIZE + chosen.to) || bestEngineMove;
        }
        break;
      }
    }

    // 1 级 / 2 级在所有根走法得分上叠加 [0, noiseRange) 均匀随机噪声选步
    if (noiseRange > 0 && lastCompletedScores) {
      let noisyBest = -INF;
      let noisyIdx = 0;
      for (let i = 0; i < rootMoves.length; i++) {
        const s = lastCompletedScores[i] + Math.random() * noiseRange;
        if (s > noisyBest) {
          noisyBest = s;
          noisyIdx = i;
        }
      }
      const chosen = rootMoves[noisyIdx];
      bestEngineMove = moveMap.get(chosen.from * BOARD_SIZE + chosen.to) || engineMoves[0];
    }

    // 校验增量哈希：搜索结束时棋盘与暗子池已还原，哈希应与根局面一致
    if (ctx.hash !== rootHash) {
      throw new Error('AI 搜索哈希不一致：make/unmake 未还原');
    }
    lastSearchStats = {
      level: lv,
      depthReached: lastCompletedDepth,
      nodes: ctx.nodes,
      aborted: ctx.aborted,
      ttEntries: ctx.tt.size,
    };

    return bestEngineMove;
  }

  // 最近一次 chooseMove 的搜索统计（仅供测试与诊断）
  let lastSearchStats = null;

  return {
    PIECE_VALUE: PIECE_VALUE,
    CROSSED_PAWN_VALUE: CROSSED_PAWN_VALUE,
    evaluate: evaluate,
    chooseMove: chooseMove,
    _debug: {
      lastSearch: function () {
        return lastSearchStats;
      },
      computeHash: computeHash,
      repetitionDrawScore: repetitionDrawScore,
      classifyPathCycle: classifyPathCycle,
    },
  };
});
