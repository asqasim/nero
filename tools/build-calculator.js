/*
 * Nero Calc generator.
 *
 * Builds the 8-bit calculator project inside a running Nero page. Paste this file into the browser console (or evaluate it with a test
 * runner), then export the project from the project menu. `NERO_CALC` may be set first to override the two event delays (in simulation passes).
 *
 * Architecture (all binary, 0-255, operations + - x):
 *   keypad -> event decode -> CAP registers (capture the pressed key at the first edge)
 *          -> ENTRY module (X*10 + digit) and ALU module (A op X) compute from registers
 *          -> after a delay long enough for the logic to settle, CK2 clocks X, A, OP, NEW, ERR
 *   A busy latch drops RDY while a key is processed; the keypad queues presses and releases them one at a time when RDY is back.
 * Timing is measured in simulation passes (one pass = one 50 ms tick), so it does not depend on the speed setting.
 */
(() => {
    const CFG = Object.assign({ Nf: 20, Ns: 24, name: 'Nero Calc' }, window.NERO_CALC || {});
    const S = state;
    // ---------- tiny circuit toolkit ----------
    const mk = (type, x, y, params) => { const c = makeComponent(type, x, y); if (params) c.params = Object.assign({}, c.params, params); return c; };
    function Ckt(ox, oy, cols, px, py) { this.comps = []; this.wires = []; this.n = 0; this.ox = ox; this.oy = oy; this.cols = cols; this.px = px; this.py = py; this.one = null; }
    Ckt.prototype.place = function (type, params) {
        const k = this.n++, col = k % this.cols, row = Math.floor(k / this.cols);
        const c = mk(type, this.ox + col * this.px, this.oy + row * this.py, params); this.comps.push(c); return c;
    };
    Ckt.prototype.w = function (net, c, pin) { if (!net) return; this.wires.push({ id: S.nextId++, from: { compId: net.c.id, portIdx: net.p }, to: { compId: c.id, portIdx: pin } }); };
    const out0 = (c) => ({ c, p: 0 });
    // constant 0 is `null` (an unconnected pin reads 0) and is folded away; constant 1 is a NOT with a floating input
    const ONE = (K) => K.one || (K.one = out0(K.place('NOT')));
    function gate2(K, type, a, b) { const g = K.place(type); K.w(a, g, 0); K.w(b, g, 1); return out0(g); }
    const AND = (K, a, b) => (!a || !b) ? null : gate2(K, 'AND', a, b);
    const OR = (K, a, b) => !a ? b : !b ? a : gate2(K, 'OR', a, b);
    const XOR = (K, a, b) => !a ? b : !b ? a : gate2(K, 'XOR', a, b);
    const NOT = (K, a) => { if (!a) return ONE(K); const g = K.place('NOT'); K.w(a, g, 0); return out0(g); };
    const ORn = (K, list) => list.reduce((acc, n) => OR(K, acc, n), null);
    function ha(K, a, b) { if (!a && !b) return { s: null, c: null }; if (!a) return { s: b, c: null }; if (!b) return { s: a, c: null }; const h = K.place('HALF_ADDER'); K.w(a, h, 0); K.w(b, h, 1); return { s: { c: h, p: 0 }, c: { c: h, p: 1 } }; }
    function fa(K, a, b, ci) {
        const n = [a, b, ci].filter(Boolean); if (n.length < 3) return ha(K, n[0] || null, n[1] || null);
        const f = K.place('FULL_ADDER'); K.w(n[0], f, 0); K.w(n[1], f, 1); K.w(n[2], f, 2); return { s: { c: f, p: 0 }, c: { c: f, p: 1 } };
    }
    function addVec(K, A, B, cin) {                                        // ripple-carry, LSB first, nulls folded
        const len = Math.max(A.length, B.length), sum = []; let carry = cin || null;
        for (let k = 0; k < len; k++) { const r = fa(K, A[k] || null, B[k] || null, carry); sum.push(r.s); carry = r.c; }
        return { sum, cout: carry };
    }
    function multiplier(K, A, X) {                                         // n x n -> 2n bits by column compression
        const n = A.length, cols = Array.from({ length: 2 * n }, () => []);
        for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) cols[i + j].push(AND(K, A[i], X[j]));
        const P = [];
        for (let k = 0; k < 2 * n; k++) {
            while (cols[k].length >= 3) { const [x, y, z] = cols[k].splice(0, 3), r = fa(K, x, y, z); cols[k].push(r.s); if (k + 1 < 2 * n && r.c) cols[k + 1].push(r.c); }
            if (cols[k].length === 2 && k < 2 * n - 1) { const [x, y] = cols[k].splice(0, 2), r = ha(K, x, y); cols[k].push(r.s); if (r.c) cols[k + 1].push(r.c); }
            P.push(cols[k][0] || null);
        }
        return P;
    }
    // ---------- modules ----------
    function makeModule(name, inNames, outNames, fn) {
        const K = new Ckt(220, 20, 12, 130, 100), pi = {}, outs = {};
        inNames.forEach((n, i) => { const c = mk('PORT_IN', 60, 40 + i * 40, { name: n }); c.params.name = n; K.comps.push(c); pi[n] = { c, p: 0 }; });
        fn(K, pi, outs);
        outNames.forEach((n, i) => { const c = mk('PORT_OUT', 60 + 130 * 14, 40 + i * 40, { name: n }); c.params.name = n; K.comps.push(c); K.w(outs[n], c, 0); });
        const id = 'm' + (S.nextId++); S.modules[id] = { name, comps: K.comps, wires: K.wires };
        return { id, name, inNames, outNames };
    }
    function instance(top, mod, cx, cy) {
        const c = makeComponent('MODULE', cx, cy); delete S.modules[c.params.def]; c.params.def = mod.id; c.params.name = ''; top.comps.push(c);
        return { c, wire: (name, net) => top.w(net, c, mod.inNames.indexOf(name)), out: (name) => ({ c, p: mod.outNames.indexOf(name) }) };
    }
    const bus = (pi, p, n) => Array.from({ length: n }, (_, k) => pi[p + k]);

    S.components = []; S.wires = []; S.modules = {}; S.editStack = []; S.nextId = 1;

    const ENTRY = makeModule('Entry X\u00d710+d', [...Array.from({ length: 8 }, (_, k) => 'X' + k), 'NEW', 'D0', 'D1', 'D2', 'D3'], [...Array.from({ length: 8 }, (_, k) => 'S' + k), 'OVF'], (K, pi, outs) => {
        const nNew = NOT(K, pi.NEW), Xm = bus(pi, 'X', 8).map(x => AND(K, x, nNew));           // a fresh entry starts from 0
        const p8 = [null, null, null, ...Xm], p2 = [null, ...Xm];                              // X*8 + X*2
        const t = addVec(K, p8, p2), u = addVec(K, t.sum, [pi.D0, pi.D1, pi.D2, pi.D3]);       // + digit
        for (let k = 0; k < 8; k++) outs['S' + k] = u.sum[k];
        // "digit refused" without waiting for the adders: X*10+d > 255  <=>  X >= 26  or  (X = 25 and d >= 6)
        const x = Xm, big = ORn(K, [x[7], x[6], x[5], AND(K, x[4], AND(K, x[3], OR(K, x[2], x[1])))]);
        const low25 = AND(K, AND(K, x[4], x[3]), AND(K, x[0], AND(K, AND(K, NOT(K, x[7]), NOT(K, x[6])), AND(K, NOT(K, x[5]), AND(K, NOT(K, x[2]), NOT(K, x[1]))))));
        outs.OVF = OR(K, big, AND(K, low25, OR(K, pi.D3, AND(K, pi.D2, pi.D1))));
    });
    const ALU = makeModule('ALU A op X', [...Array.from({ length: 8 }, (_, k) => 'A' + k), ...Array.from({ length: 8 }, (_, k) => 'X' + k), 'SUB', 'MUL'], [...Array.from({ length: 8 }, (_, k) => 'R' + k), 'OVF'], (K, pi, outs) => {
        const A = bus(pi, 'A', 8), X = bus(pi, 'X', 8), Y = X.map(x => XOR(K, x, pi.SUB)), as = addVec(K, A, Y, pi.SUB);     // A + X, or A + ~X + 1
        const ovfAS = XOR(K, as.cout, pi.SUB), P = multiplier(K, A, X), ovfM = ORn(K, P.slice(8)), nMul = NOT(K, pi.MUL);
        for (let k = 0; k < 8; k++) outs['R' + k] = OR(K, AND(K, P[k], pi.MUL), AND(K, as.sum[k], nMul));
        outs.OVF = OR(K, AND(K, ovfM, pi.MUL), AND(K, ovfAS, nMul));
    });
    const delayMod = (n) => makeModule(`Delay ${n} passes`, ['IN'], ['OUT'], (K, pi, outs) => { let a = pi.IN; for (let i = 0; i < n; i++) { const b = K.place('BUF'); K.w(a, b, 0); a = out0(b); } outs.OUT = a; });
    const DF = delayMod(CFG.Nf), DS = delayMod(CFG.Ns), D3 = delayMod(3);

    // ---------- top level ----------
    const T = new Ckt(760, 80, 9, 120, 90);
    const reg = (N, init) => { const r = T.place('REGISTER', { bits: N, init }); return { c: r, D: (k, net) => T.w(net, r, 3 + (N - 1 - k)), Q: (k) => ({ c: r, p: N - 1 - k }), EN: (n) => T.w(n, r, 0), CLK: (n) => T.w(n, r, 1) }; };
    // parts are drawn at 1.25x their nominal size, so the face is laid out in those pixels
    const face = { x: 40, y: 40 };
    const frame = mk('FRAME', 0, 0, { title: CFG.name, color: 'teal', w: 400, h: 790 }); frame.x = face.x; frame.y = face.y; T.comps.push(frame);
    const disp = mk('DISP_DEC', 0, 0, { lead0: false, signed: false, pins: 'bottom' }); disp.x = face.x + 120; disp.y = face.y + 70; T.comps.push(disp);
    const kp = mk('CALCPAD', 0, 0); kp.x = face.x + 68; kp.y = face.y + 400; T.comps.push(kp);
    const K = (i) => ({ c: kp, p: i }), kD = [K(0), K(1), K(2), K(3)], kDIG = K(4), kADD = K(5), kSUB = K(6), kMUL = K(7), kEQ = K(9), kCLR = K(10), kDEL = K(11);

    const Efast = ORn(T, [kDIG, kCLR, kDEL]), Eslow = ORn(T, [kADD, kSUB, kMUL, kEQ]), Eany = OR(T, Efast, Eslow);
    const capA = reg(8, 0), capB = reg(3, 0), X = reg(8, 0), A = reg(8, 0), OP = reg(3, 0), NEW = reg(1, 1), ERR = reg(1, 0);
    [0, 1, 2, 3].forEach(k => capA.D(k, kD[k])); capA.D(4, kDIG); capA.D(5, kADD); capA.D(6, kSUB); capA.D(7, kMUL);
    capB.D(0, kEQ); capB.D(1, kCLR); capB.D(2, kDEL); capA.CLK(Eany); capB.CLK(Eany);
    const cDig = capA.Q(4), cAdd = capA.Q(5), cSub = capA.Q(6), cMul = capA.Q(7), cEq = capB.Q(0), cClr = capB.Q(1), cDel = capB.Q(2);
    const opAdd = OP.Q(0), opSub = OP.Q(1), opMul = OP.Q(2);

    const ent = instance(T, ENTRY, 2100, 330), alu = instance(T, ALU, 2100, 780);
    for (let k = 0; k < 8; k++) { ent.wire('X' + k, X.Q(k)); alu.wire('A' + k, A.Q(k)); alu.wire('X' + k, X.Q(k)); }
    ent.wire('NEW', NEW.Q(0)); [0, 1, 2, 3].forEach(k => ent.wire('D' + k, capA.Q(k))); alu.wire('SUB', opSub); alu.wire('MUL', opMul);

    const hasOp = ORn(T, [opAdd, opSub, opMul]), nHasOp = NOT(T, hasOp), isOpEq = ORn(T, [cAdd, cSub, cMul, cEq]);
    const nErr = NOT(T, ERR.Q(0)), enAll = OR(T, nErr, cClr), ovf = AND(T, hasOp, alu.out('OVF'));
    const okOp = AND(T, isOpEq, NOT(T, ovf)), okDig = AND(T, cDig, NOT(T, ent.out('OVF')));
    const anyOk = ORn(T, [okDig, okOp, cClr, cDel]), enX = AND(T, enAll, anyOk), enA = AND(T, enAll, OR(T, okOp, cClr));
    for (let k = 0; k < 8; k++) {
        const res = OR(T, AND(T, alu.out('R' + k), hasOp), AND(T, X.Q(k), nHasOp));          // no pending operator: the entered value passes through
        X.D(k, OR(T, AND(T, ent.out('S' + k), cDig), AND(T, res, isOpEq))); A.D(k, AND(T, res, isOpEq));
    }
    X.EN(enX); A.EN(enA); OP.EN(enA); NEW.EN(enX); ERR.EN(OR(T, AND(T, AND(T, isOpEq, ovf), nErr), cClr));
    OP.D(0, cAdd); OP.D(1, cSub); OP.D(2, cMul); NEW.D(0, NOT(T, cDig)); ERR.D(0, AND(T, isOpEq, ovf));

    const dF = instance(T, DF, 2500, 200), dS = instance(T, DS, 2500, 400); dF.wire('IN', Efast); dS.wire('IN', Eslow);
    const CK2 = OR(T, dF.out('OUT'), dS.out('OUT')); [X, A, OP, NEW, ERR].forEach(r => r.CLK(CK2));
    const d3 = instance(T, D3, 2500, 600); d3.wire('IN', CK2);
    const busy = T.place('SR_LATCH'); T.w(Eany, busy, 0); T.w(d3.out('OUT'), busy, 1);       // set by any key, cleared once the registers have been clocked
    T.w(NOT(T, out0(busy)), kp, 0);                                                          // RDY

    for (let j = 0; j < 8; j++) T.w({ c: X.c, p: j }, disp, j);                              // both are MSB-first
    // panel face: status lamps with labels
    const lamp = (i, net, label, color) => {
        const cx = face.x + 44 + i * 68, b = mk('BULB', 0, 0); b.x = cx; b.y = face.y + 235; T.comps.push(b); T.w(net, b, 0);
        const n = mk('BANNER', 0, 0, { text: label, color, level: 3, w: 68, h: 30 }); n.x = cx - 12; n.y = face.y + 315; T.comps.push(n);
    };
    lamp(0, opAdd, '+', 'teal'); lamp(1, opSub, '\u2212', 'teal'); lamp(2, opMul, '\u00d7', 'teal'); lamp(3, ERR.Q(0), 'ERR', 'rose'); lamp(4, out0(busy), 'BUSY', 'amber');
    const title = mk('BANNER', 0, 0, { text: 'Control & datapath (not shown in panel mode)', color: 'gray', level: 2, w: 520, h: 40, panel: false }); title.x = 760 - 30; title.y = 20; T.comps.push(title);

    S.components = [...T.comps]; S.wires = T.wires;
    window.CALC_REFS = { kp, X: X.c, A: A.c, OP: OP.c, NEW: NEW.c, ERR: ERR.c, disp };
    return { parts: S.components.length, wires: S.wires.length, modules: Object.keys(S.modules).length, comps: S.components.map(c => c.type) };
})();
