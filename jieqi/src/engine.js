/**
 * 混乱揭棋（全乱揭棋）规则引擎
 *
 * UMD 模块：
 * - 浏览器环境挂载到 window.JieqiEngine
 * - Node 环境通过 module.exports 导出
 *
 * 规则依据：docs/reverse-notes.md（设计稿 §0.1）
 * - 棋盘 9 列 × 10 行，索引 y * 9 + x；y = 0 为黑方底线，y = 9 为红方底线
 * - 将（黑，(4,0)）与帅（红，(4,9)）开局翻开在原位；其余 30 子红黑混洗扣放
 * - 暗子第一步按所在开局格的标准棋种走法走，走完当场翻开并按真实颜色归属
 * - 先吃后翻；任何一方均可吃任意暗子（含己方半场暗子），吃到自己的子同样拿掉
 * - 翻开后：兵/卒按真实颜色前进、过河后可横走；士、象不受九宫和河界限制
 * - 吃掉对方将帅即胜；不禁送将（不检查己方被将或将帅照面，照面可直接飞将吃将）
 * - 和棋：三次重复局面判和；双方各 60 步（120 半回合）无吃子判和
 * - 长将判负：同一公开局面重复 3 次时，若其中一方在循环内每步都将军，则将军方判负；
 *   长捉与其他重复判和（设计稿 §0.1：长将判负、长捉第一版判和）
 * - 对局状态额外记录 positionHistory（局面键按半回合顺序）与 checkFlags（每步是否将军），
 *   供长将分类使用；applyMove 保持不可变，返回全新状态
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory();
  } else {
    root.JieqiEngine = factory();
  }
})(typeof globalThis !== 'undefined' ? globalThis : this, function () {
  'use strict';

  const COLS = 9;
  const ROWS = 10;
  const BOARD_SIZE = COLS * ROWS; // 90

  const RED = 'red';
  const BLACK = 'black';

  // 棋种代码：车/马/象/士/将帅/炮/兵
  const PIECE_TYPES = ['R', 'H', 'E', 'A', 'K', 'C', 'P'];
  const NON_KING_TYPES = ['R', 'H', 'E', 'A', 'C', 'P'];

  // 每方除将帅外的 15 枚棋子构成
  const SIDE_POOL_TEMPLATE = {
    R: 2,
    H: 2,
    E: 2,
    A: 2,
    C: 2,
    P: 5,
  };

  // 开局 30 个暗子格的标准位置定义（含所在半场与位置棋种）
  // 黑方在上方（y = 0..4），红方在下方（y = 5..9）
  const INITIAL_DARK_SLOTS = [
    // 黑方底线 y = 0（(4,0) 为翻开的黑将，不在此列表）
    { x: 0, y: 0, side: BLACK, positionType: 'R' },
    { x: 1, y: 0, side: BLACK, positionType: 'H' },
    { x: 2, y: 0, side: BLACK, positionType: 'E' },
    { x: 3, y: 0, side: BLACK, positionType: 'A' },
    { x: 5, y: 0, side: BLACK, positionType: 'A' },
    { x: 6, y: 0, side: BLACK, positionType: 'E' },
    { x: 7, y: 0, side: BLACK, positionType: 'H' },
    { x: 8, y: 0, side: BLACK, positionType: 'R' },
    // 黑方炮位 y = 2
    { x: 1, y: 2, side: BLACK, positionType: 'C' },
    { x: 7, y: 2, side: BLACK, positionType: 'C' },
    // 黑方卒位 y = 3
    { x: 0, y: 3, side: BLACK, positionType: 'P' },
    { x: 2, y: 3, side: BLACK, positionType: 'P' },
    { x: 4, y: 3, side: BLACK, positionType: 'P' },
    { x: 6, y: 3, side: BLACK, positionType: 'P' },
    { x: 8, y: 3, side: BLACK, positionType: 'P' },

    // 红方兵位 y = 6
    { x: 0, y: 6, side: RED, positionType: 'P' },
    { x: 2, y: 6, side: RED, positionType: 'P' },
    { x: 4, y: 6, side: RED, positionType: 'P' },
    { x: 6, y: 6, side: RED, positionType: 'P' },
    { x: 8, y: 6, side: RED, positionType: 'P' },
    // 红方炮位 y = 7
    { x: 1, y: 7, side: RED, positionType: 'C' },
    { x: 7, y: 7, side: RED, positionType: 'C' },
    // 红方底线 y = 9（(4,9) 为翻开的红帅，不在此列表）
    { x: 0, y: 9, side: RED, positionType: 'R' },
    { x: 1, y: 9, side: RED, positionType: 'H' },
    { x: 2, y: 9, side: RED, positionType: 'E' },
    { x: 3, y: 9, side: RED, positionType: 'A' },
    { x: 5, y: 9, side: RED, positionType: 'A' },
    { x: 6, y: 9, side: RED, positionType: 'E' },
    { x: 7, y: 9, side: RED, positionType: 'H' },
    { x: 8, y: 9, side: RED, positionType: 'R' },
  ];

  function idx(x, y) {
    return y * COLS + x;
  }

  function inBounds(x, y) {
    return x >= 0 && x < COLS && y >= 0 && y < ROWS;
  }

  function opponent(side) {
    return side === RED ? BLACK : RED;
  }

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

  function createFullPool() {
    return {
      red: Object.assign({}, SIDE_POOL_TEMPLATE),
      black: Object.assign({}, SIDE_POOL_TEMPLATE),
    };
  }

  /**
   * 计算未翻开暗子的剩余（颜色 × 棋种）计数。
   * 正常对局中直接从 state.pool 读取（绝不窥探暗子 hidden 字段）；
   * 若测试代码手工构造了不含 pool 的局面，则回退扫描棋盘统计。
   */
  function remainingPool(state) {
    if (state && state.pool) {
      return clonePool(state.pool);
    }
    const pool = {
      red: { R: 0, H: 0, E: 0, A: 0, C: 0, P: 0 },
      black: { R: 0, H: 0, E: 0, A: 0, C: 0, P: 0 },
    };
    const board = state.board;
    for (let i = 0; i < BOARD_SIZE; i++) {
      const p = board[i];
      if (p && p.dark && p.hidden) {
        pool[p.hidden.color][p.hidden.type]++;
      }
    }
    return pool;
  }

  /**
   * 根据公开局面 + 行棋方 + 剩余暗子池计数生成局面键（用于三次重复判定）。
   * 严格不使用暗子 hidden 真实身份。
   */
  function positionKey(board, turn, pool) {
    let key = turn === RED ? 'r:' : 'b:';
    for (let i = 0; i < BOARD_SIZE; i++) {
      const p = board[i];
      if (!p) {
        key += '.';
      } else if (p.dark) {
        // 暗子只记所在半场与位置棋种
        key += (p.color === RED ? '+' : '-') + p.type;
      } else {
        key += p.color === RED ? p.type : p.type.toLowerCase();
      }
    }
    key += '|';
    for (let i = 0; i < NON_KING_TYPES.length; i++) {
      const t = NON_KING_TYPES[i];
      key += pool.red[t] + ',';
    }
    key += '|';
    for (let i = 0; i < NON_KING_TYPES.length; i++) {
      const t = NON_KING_TYPES[i];
      key += pool.black[t] + ',';
    }
    return key;
  }

  /**
   * 构造全新混乱揭棋对局。
   * @param {Function} [rng] 可选随机函数，返回 [0, 1) 区间浮点数，默认 Math.random
   */
  function createGame(rng) {
    const rand = typeof rng === 'function' ? rng : Math.random;

    // 准备 30 枚待洗牌的真实身份（红 15、黑 15）
    const hiddenPieces = [];
    const colors = [RED, BLACK];
    for (let ci = 0; ci < colors.length; ci++) {
      const c = colors[ci];
      for (let ti = 0; ti < NON_KING_TYPES.length; ti++) {
        const t = NON_KING_TYPES[ti];
        const count = SIDE_POOL_TEMPLATE[t];
        for (let k = 0; k < count; k++) {
          hiddenPieces.push({ type: t, color: c });
        }
      }
    }

    // Fisher-Yates 洗牌
    for (let i = hiddenPieces.length - 1; i > 0; i--) {
      const r = rand();
      const j = Math.floor(r * (i + 1));
      const tmp = hiddenPieces[i];
      hiddenPieces[i] = hiddenPieces[j];
      hiddenPieces[j] = tmp;
    }

    const board = new Array(BOARD_SIZE).fill(null);

    // 将帅开局翻开在原位：黑方底线 y=0 的 (4,0)，红方底线 y=9 的 (4,9)
    board[idx(4, 0)] = { type: 'K', color: BLACK, dark: false };
    board[idx(4, 9)] = { type: 'K', color: RED, dark: false };

    // 30 枚暗子扣放至双方开局位置
    for (let i = 0; i < INITIAL_DARK_SLOTS.length; i++) {
      const slot = INITIAL_DARK_SLOTS[i];
      board[idx(slot.x, slot.y)] = {
        type: slot.positionType,
        positionType: slot.positionType,
        color: slot.side, // 暗子未翻开前由所在半场一方控制
        dark: true,
        hidden: {
          type: hiddenPieces[i].type,
          color: hiddenPieces[i].color,
        },
      };
    }

    const pool = createFullPool();
    const initialKey = positionKey(board, RED, pool);
    const positionCounts = {};
    positionCounts[initialKey] = 1;

    return {
      board: board,
      turn: RED, // 红方先行
      plies: 0,
      pliesSinceCapture: 0,
      pool: pool,
      positionCounts: positionCounts,
      positionHistory: [initialKey],
      checkFlags: [],
      capturedBy: { red: [], black: [] },
      lastMove: null,
      info: null,
    };
  }

  /**
   * 构造走法对象中的公开被吃子描述（绝不暴露 hidden）。
   */
  function describeCapture(target) {
    if (!target) return null;
    if (target.dark) {
      return {
        type: target.type,
        positionType: target.positionType || target.type,
        color: target.color,
        dark: true,
      };
    }
    return {
      type: target.type,
      color: target.color,
      dark: false,
    };
  }

  /**
   * 判断 side 方的棋子能否落子到 target 所在格：
   * - 空格可走
   * - 任意暗子均可吃（不论在哪半场、不论真实颜色）
   * - 明子仅可吃对方颜色的明子
   */
  function canLandOn(target, side) {
    if (!target) return true;
    if (target.dark) return true;
    return target.color !== side;
  }

  /**
   * 生成某一方的全部合法走法（不禁送将，不过滤被将或将帅照面）。
   * 仅使用公开棋盘信息，绝不读取暗子 hidden。
   */
  function legalMoves(state, side) {
    const moveSide = side || state.turn;
    const board = state.board;
    const moves = [];

    const pushMove = function (from, to, isFlip) {
      const target = board[to];
      moves.push({
        from: from,
        to: to,
        capture: describeCapture(target),
        isFlip: isFlip,
      });
    };

    for (let from = 0; from < BOARD_SIZE; from++) {
      const piece = board[from];
      if (!piece) continue;
      if (piece.color !== moveSide) continue;

      const x = from % COLS;
      const y = (from - x) / COLS;
      const isDark = Boolean(piece.dark);
      const pType = isDark ? (piece.positionType || piece.type) : piece.type;

      if (pType === 'R') {
        // 车：四向直线滑行，遇第一子可吃则止
        const dirs = [
          [1, 0],
          [-1, 0],
          [0, 1],
          [0, -1],
        ];
        for (let d = 0; d < 4; d++) {
          let nx = x + dirs[d][0];
          let ny = y + dirs[d][1];
          while (inBounds(nx, ny)) {
            const to = idx(nx, ny);
            const target = board[to];
            if (!target) {
              pushMove(from, to, isDark);
            } else {
              if (canLandOn(target, moveSide)) {
                pushMove(from, to, isDark);
              }
              break;
            }
            nx += dirs[d][0];
            ny += dirs[d][1];
          }
        }
      } else if (pType === 'C') {
        // 炮：无子直行，隔一炮架吃子
        const dirs = [
          [1, 0],
          [-1, 0],
          [0, 1],
          [0, -1],
        ];
        for (let d = 0; d < 4; d++) {
          let nx = x + dirs[d][0];
          let ny = y + dirs[d][1];
          let jumped = false;
          while (inBounds(nx, ny)) {
            const to = idx(nx, ny);
            const target = board[to];
            if (!jumped) {
              if (!target) {
                pushMove(from, to, isDark);
              } else {
                jumped = true;
              }
            } else if (target) {
              if (canLandOn(target, moveSide)) {
                pushMove(from, to, isDark);
              }
              break;
            }
            nx += dirs[d][0];
            ny += dirs[d][1];
          }
        }
      } else if (pType === 'H') {
        // 马：日字步，检查蹩马腿
        const horseSteps = [
          { lx: 1, ly: 0, dx: 2, dy: 1 },
          { lx: 1, ly: 0, dx: 2, dy: -1 },
          { lx: -1, ly: 0, dx: -2, dy: 1 },
          { lx: -1, ly: 0, dx: -2, dy: -1 },
          { lx: 0, ly: 1, dx: 1, dy: 2 },
          { lx: 0, ly: 1, dx: -1, dy: 2 },
          { lx: 0, ly: -1, dx: 1, dy: -2 },
          { lx: 0, ly: -1, dx: -1, dy: -2 },
        ];
        for (let i = 0; i < horseSteps.length; i++) {
          const s = horseSteps[i];
          const nx = x + s.dx;
          const ny = y + s.dy;
          if (!inBounds(nx, ny)) continue;
          const leg = idx(x + s.lx, y + s.ly);
          if (board[leg] !== null) continue; // 蹩马腿
          const to = idx(nx, ny);
          if (canLandOn(board[to], moveSide)) {
            pushMove(from, to, isDark);
          }
        }
      } else if (pType === 'E') {
        // 象/相：田字步，检查塞象眼；暗子不过河，翻开后不受河界限制
        const eleSteps = [
          [2, 2],
          [2, -2],
          [-2, 2],
          [-2, -2],
        ];
        for (let i = 0; i < 4; i++) {
          const dx = eleSteps[i][0];
          const dy = eleSteps[i][1];
          const nx = x + dx;
          const ny = y + dy;
          if (!inBounds(nx, ny)) continue;
          if (isDark && !inOwnHalf(ny, moveSide)) continue; // 暗象不可过河
          const eye = idx(x + dx / 2, y + dy / 2);
          if (board[eye] !== null) continue; // 塞象眼
          const to = idx(nx, ny);
          if (canLandOn(board[to], moveSide)) {
            pushMove(from, to, isDark);
          }
        }
      } else if (pType === 'A') {
        // 士/仕：斜行一格；暗子不出九宫，翻开后不受九宫限制
        const advSteps = [
          [1, 1],
          [1, -1],
          [-1, 1],
          [-1, -1],
        ];
        for (let i = 0; i < 4; i++) {
          const nx = x + advSteps[i][0];
          const ny = y + advSteps[i][1];
          if (!inBounds(nx, ny)) continue;
          if (isDark && !inPalace(nx, ny, moveSide)) continue; // 暗士不可出九宫
          const to = idx(nx, ny);
          if (canLandOn(board[to], moveSide)) {
            pushMove(from, to, isDark);
          }
        }
      } else if (pType === 'P') {
        // 兵/卒：按颜色向前（红 -y，黑 +y）；过河后可左右横走（暗兵位于未过河位置，不可横走）
        const forwardY = moveSide === RED ? y - 1 : y + 1;
        if (inBounds(x, forwardY)) {
          const to = idx(x, forwardY);
          if (canLandOn(board[to], moveSide)) {
            pushMove(from, to, isDark);
          }
        }
        if (!isDark && hasCrossedRiver(y, moveSide)) {
          if (x - 1 >= 0) {
            const toLeft = idx(x - 1, y);
            if (canLandOn(board[toLeft], moveSide)) {
              pushMove(from, toLeft, false);
            }
          }
          if (x + 1 < COLS) {
            const toRight = idx(x + 1, y);
            if (canLandOn(board[toRight], moveSide)) {
              pushMove(from, toRight, false);
            }
          }
        }
      } else if (pType === 'K') {
        // 将/帅：九宫内正交一格 + 将帅照面可直接飞将吃对方将帅
        const kingSteps = [
          [1, 0],
          [-1, 0],
          [0, 1],
          [0, -1],
        ];
        for (let i = 0; i < 4; i++) {
          const nx = x + kingSteps[i][0];
          const ny = y + kingSteps[i][1];
          if (!inPalace(nx, ny, moveSide)) continue;
          const to = idx(nx, ny);
          if (canLandOn(board[to], moveSide)) {
            pushMove(from, to, false);
          }
        }
        // 飞将（照面直接吃对方将帅）
        const dirY = moveSide === RED ? -1 : 1;
        let scanY = y + dirY;
        while (scanY >= 0 && scanY < ROWS) {
          const scanIdx = idx(x, scanY);
          const blocker = board[scanIdx];
          if (blocker) {
            if (!blocker.dark && blocker.type === 'K' && blocker.color !== moveSide) {
              pushMove(from, scanIdx, false);
            }
            break;
          }
          scanY += dirY;
        }
      }
    }

    return moves;
  }

  /**
   * 判断在 board 局面下 moverSide 一方是否正在将军（对方将帅可被直接吃掉）。
   * 仅使用公开棋盘信息；将帅照面（飞将）同样算将军。
   */
  function moveGivesCheck(board, moverSide) {
    const opp = opponent(moverSide);
    let kingIdx = -1;
    for (let i = 0; i < BOARD_SIZE; i++) {
      const p = board[i];
      if (p && !p.dark && p.type === 'K' && p.color === opp) {
        kingIdx = i;
        break;
      }
    }
    if (kingIdx < 0) return false;
    const moves = legalMoves({ board: board, turn: moverSide }, moverSide);
    for (let i = 0; i < moves.length; i++) {
      if (moves[i].to === kingIdx) return true;
    }
    return false;
  }

  /**
   * 对当前已出现 >= 3 次的重复局面分类：
   * - 若循环内某一方每步都将军（长将），返回 { kind: 'long-check', loser: 该方 }；
   * - 否则（长捉或普通重复）返回 { kind: 'repetition' }。
   * 依赖 state.positionHistory（局面键按半回合顺序，index = 半回合数）与
   * state.checkFlags（第 p 个半回合是否将军，存在 checkFlags[p - 1]）。
   * 历史缺失时一律按普通重复处理。
   */
  function classifyRepetition(state) {
    const history = state.positionHistory;
    const flags = state.checkFlags;
    if (!history || !flags) return { kind: 'repetition' };
    const pool = remainingPool(state);
    const key = positionKey(state.board, state.turn, pool);
    let firstIdx = -1;
    let count = 0;
    for (let i = 0; i < history.length; i++) {
      if (history[i] === key) {
        if (firstIdx < 0) firstIdx = i;
        count++;
      }
    }
    if (count < 3 || firstIdx < 0) return { kind: 'repetition' };
    // 循环内的半回合：第 p 个半回合（1-based）由 p 为奇数时红方走、偶数时黑方走
    const totalPlies = history.length - 1;
    const sideCheckedAll = { red: true, black: true };
    const sideMoved = { red: false, black: false };
    for (let p = firstIdx + 1; p <= totalPlies; p++) {
      const side = p % 2 === 1 ? RED : BLACK;
      sideMoved[side] = true;
      if (!flags[p - 1]) sideCheckedAll[side] = false;
    }
    const redLong = sideMoved.red && sideCheckedAll.red;
    const blackLong = sideMoved.black && sideCheckedAll.black;
    if (redLong && !blackLong) return { kind: 'long-check', loser: RED };
    if (blackLong && !redLong) return { kind: 'long-check', loser: BLACK };
    return { kind: 'repetition' };
  }

  /**
   * 执行一步走法并返回全新状态（绝不原地修改旧状态）。
   * 附带 state.info：{ captured, revealed, won }。
   * - 先吃后翻：若目标格有子，先吃掉（若目标是暗子则翻开确认真实身份）；
   * - 若行棋子是暗子，移动到目标格后翻开，按 hidden 决定真实棋种与归属颜色。
   */
  function applyMove(state, move) {
    const from = move.from;
    const to = move.to;
    const mover = state.board[from];
    if (!mover) {
      throw new Error('Invalid move: no piece at from=' + from);
    }

    const moverSide = mover.color;
    const target = state.board[to];

    // 浅拷贝棋盘数组（每个未动棋子保持不可变，变动格创建新对象）
    const newBoard = state.board.slice();
    const newPool = remainingPool(state);

    let capturedInfo = null;
    let won = false;

    const newCapturedBy = {
      red: state.capturedBy ? state.capturedBy.red.slice() : [],
      black: state.capturedBy ? state.capturedBy.black.slice() : [],
    };

    // 1. 先处理吃子（含吃暗子时翻开）
    if (target) {
      if (target.dark) {
        const realCap = target.hidden;
        if (!realCap) {
          throw new Error('Dark captured piece missing hidden identity at ' + to);
        }
        capturedInfo = {
          type: realCap.type,
          color: realCap.color,
          wasDark: true,
          positionType: target.positionType || target.type,
        };
        if (newPool[realCap.color][realCap.type] > 0) {
          newPool[realCap.color][realCap.type]--;
        }
      } else {
        capturedInfo = {
          type: target.type,
          color: target.color,
          wasDark: false,
        };
        if (target.type === 'K' && target.color !== moverSide) {
          won = true;
        }
      }
      // 吃掉的子（即便是自己的暗子）摆在吃子者一侧
      newCapturedBy[moverSide].push({
        type: capturedInfo.type,
        color: capturedInfo.color,
        wasDark: capturedInfo.wasDark,
      });
    }

    // 2. 移动并处理暗子翻开
    let revealedInfo = null;
    newBoard[from] = null;

    if (mover.dark) {
      const realMover = mover.hidden;
      if (!realMover) {
        throw new Error('Dark moving piece missing hidden identity at ' + from);
      }
      const posType = mover.positionType || mover.type;
      newBoard[to] = {
        type: realMover.type,
        color: realMover.color,
        dark: false,
      };
      revealedInfo = {
        type: realMover.type,
        color: realMover.color,
        positionType: posType,
        from: from,
        to: to,
      };
      if (newPool[realMover.color][realMover.type] > 0) {
        newPool[realMover.color][realMover.type]--;
      }
    } else {
      newBoard[to] = {
        type: mover.type,
        color: mover.color,
        dark: false,
      };
    }

    const nextTurn = opponent(state.turn);
    const nextPlies = state.plies + 1;
    const nextPliesSinceCapture = target ? 0 : state.pliesSinceCapture + 1;

    // 3. 更新局面重复计数（使用公开局面 + 剩余暗子池，不含 hidden）
    const newPositionCounts = Object.assign({}, state.positionCounts);
    const key = positionKey(newBoard, nextTurn, newPool);
    newPositionCounts[key] = (newPositionCounts[key] || 0) + 1;

    // 4. 记录局面历史与本步是否将军（供长将判负分类使用）
    const prevHistory = state.positionHistory
      ? state.positionHistory
      : [positionKey(state.board, state.turn, remainingPool(state))];
    const newPositionHistory = prevHistory.slice();
    newPositionHistory.push(key);
    const newCheckFlags = state.checkFlags ? state.checkFlags.slice() : [];
    newCheckFlags.push(won ? false : moveGivesCheck(newBoard, moverSide));

    const info = {
      captured: capturedInfo,
      revealed: revealedInfo,
      won: won,
    };

    return {
      board: newBoard,
      turn: nextTurn,
      plies: nextPlies,
      pliesSinceCapture: nextPliesSinceCapture,
      pool: newPool,
      positionCounts: newPositionCounts,
      positionHistory: newPositionHistory,
      checkFlags: newCheckFlags,
      capturedBy: newCapturedBy,
      lastMove: { from: from, to: to },
      info: info,
    };
  }

  /**
   * 判定对局是否结束：
   * 1. 一方将/帅被吃（general-captured） -> 吃将方胜
   * 2. 同一公开局面+剩余池出现 >= 3 次：
   *    - 循环内某一方每步都将军（长将） -> 将军方判负（long-check）
   *    - 长捉与其他重复 -> 判和（threefold-repetition）
   * 3. 轮走方无合法走法（no-moves） -> 轮走方判负，对手胜
   * 4. 连续 120 半回合（双方各 60 步）无吃子（no-capture-60） -> 判和
   */
  function isGameOver(state) {
    const board = state.board;
    let hasRedKing = false;
    let hasBlackKing = false;

    for (let i = 0; i < BOARD_SIZE; i++) {
      const p = board[i];
      if (p && !p.dark && p.type === 'K') {
        if (p.color === RED) hasRedKing = true;
        else if (p.color === BLACK) hasBlackKing = true;
      }
    }

    if (!hasRedKing && !hasBlackKing) {
      return { over: true, winner: null, reason: 'draw' };
    }
    if (!hasRedKing) {
      return { over: true, winner: BLACK, reason: 'general-captured' };
    }
    if (!hasBlackKing) {
      return { over: true, winner: RED, reason: 'general-captured' };
    }

    // 检查三次重复局面：长将判负，长捉与其他重复判和
    if (state.positionCounts) {
      const pool = remainingPool(state);
      const key = positionKey(board, state.turn, pool);
      if ((state.positionCounts[key] || 0) >= 3) {
        const cls = classifyRepetition(state);
        if (cls.kind === 'long-check') {
          return { over: true, winner: opponent(cls.loser), reason: 'long-check' };
        }
        return { over: true, winner: null, reason: 'threefold-repetition' };
      }
    }

    // 检查轮走方是否无合法走法（困毙判负）
    const moves = legalMoves(state, state.turn);
    if (moves.length === 0) {
      return { over: true, winner: opponent(state.turn), reason: 'no-moves' };
    }

    // 检查双方各 60 步（120 半回合）无吃子判和
    if (state.pliesSinceCapture >= 120) {
      return { over: true, winner: null, reason: 'no-capture-60' };
    }

    return { over: false, winner: null, reason: null };
  }

  return {
    COLS: COLS,
    ROWS: ROWS,
    BOARD_SIZE: BOARD_SIZE,
    RED: RED,
    BLACK: BLACK,
    PIECE_TYPES: PIECE_TYPES,
    NON_KING_TYPES: NON_KING_TYPES,
    INITIAL_DARK_SLOTS: INITIAL_DARK_SLOTS,
    idx: idx,
    opponent: opponent,
    positionKey: positionKey,
    moveGivesCheck: moveGivesCheck,
    classifyRepetition: classifyRepetition,
    createGame: createGame,
    legalMoves: legalMoves,
    applyMove: applyMove,
    isGameOver: isGameOver,
    remainingPool: remainingPool,
  };
});
