"""Cost script: two-server cube PIR (CGKS, d = 3) with subset-XOR table preprocessing ("CUBE-T"),
rules.md revision 6.4.

Standard library only, exact integers, deterministic.  It evaluates exactly the expressions of the cost theorem in
proof.md (section 0), lists the native point, and builds every circuit gate by gate at small parameters.

Parameters: integers a, b >= 1, m3 >= 2, g1, g2 >= 1.  m1 = 2^a, m2 = 2^b, n0 = m1 m2 m3, M = m1 + m2 + m3.
Dimension 3 is cut into K1 = ceil(m3/g1) chunks (sizes s_c), dimension 2 into K2 = ceil(m2/g2) chunks (sizes r_d).
Table A holds, for every chunk c and every pattern P in {0,1}^{s_c}, the m1 x m2 plane
    A[c][P][al, be] = XOR_{k : P_k = 1} x[al, be, c g1 + k],
table B holds, for every chunk d and every pattern Q in {0,1}^{r_d}, the m1 x m3 plane
    B[d][Q][al, ga] = XOR_{k : Q_k = 1} x[al, d g2 + k, ga].
The answer reads, for every chunk, the plane named by the chunk's query bits (the query bits are the read offset).
The layout needs w | m1 m2 and w | m1 m3 (section 0 of proof.md).
"""
import random

W = 32768


def ceil_div(a, b):
    return -(-a // b)


def index_width(n):
    return (n - 1).bit_length()


# ------------------------------------------------------------------------------------------ exact gate counts
def dec_count(G, k):
    """Gates of DEC(G, k): one-hot of a k-bit value v known to lie in [0, G), 2^(k-1) < G <= 2^k."""
    assert k >= 1 and (1 << (k - 1)) < G <= (1 << k)
    if k == 1:
        return 0
    k1 = k // 2
    k2 = k - k1
    H = ceil_div(G, 1 << k1)
    single = (2 << k1) - G if H == 2 else 0          # low values Lo whose high part is forced to 0
    last1 = 1 if G - (H - 1) * (1 << k1) == 1 else 0  # the last high value admits only Lo = 0
    return (G - single - last1) + dec_count(H, k2) + dec_count(1 << k1, k1)



# ------------------------------------------------------------------------------- gate-level circuit builder
# A wire is a literal (node, neg): node >= 0 is a circuit node, node = -1 is the constant 0 (neg flips it to 1).
# A gate is any function of two wires (4-bit truth table, bit 2x+y = f(x, y)); negations of its inputs are
# absorbed into its table, so no NOT gate is ever built.  Every gate built feeds an output (checked).
class Circ:
    def __init__(self):
        self.nodes = []                       # ("in",) or ("g", table, a_node, b_node)
        self.memo = {}

    def input(self):
        self.nodes.append(("in",))
        return (len(self.nodes) - 1, 0)

    def gate(self, table, a, b):
        (an, ana), (bn, bnb) = a, b
        assert an >= 0 and bn >= 0 and an != bn, "builder never applies a gate to a constant or twice to a wire"
        t = 0
        for x in (0, 1):
            for y in (0, 1):
                if (table >> (2 * (x ^ ana) + (y ^ bnb))) & 1:
                    t |= 1 << (2 * x + y)
        if an > bn:
            an, bn = bn, an
            t = sum(((t >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        assert t not in (0, 15, 0b1100, 0b0011, 0b1010, 0b0101), "degenerate gate"
        key = ("g", t, an, bn)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return (self.memo[key], 0)

    def AND(self, a, b):
        return self.gate(0b1000, a, b)

    def OR(self, a, b):
        return self.gate(0b1110, a, b)

    def XOR(self, a, b):
        return self.gate(0b0110, a, b)

    def MUX(self, s, a, b):
        """s ? b : a  =  a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def reachable(self, outs):
        seen, st = set(), [o[0] for o in outs if o[0] >= 0]
        while st:
            u = st.pop()
            if u in seen:
                continue
            seen.add(u)
            nd = self.nodes[u]
            if nd[0] == "g":
                st += [nd[2], nd[3]]
        return seen

    def size(self, outs):
        return sum(1 for u in self.reachable(outs) if self.nodes[u][0] == "g")


def build_dec(c, G, bits):
    """DEC(G, k) on k = len(bits) wires (LSB first), 2^(k-1) < G <= 2^k: list of G one-hot literals e_v."""
    k = len(bits)
    assert k >= 1 and (1 << (k - 1)) < G <= (1 << k)
    if k == 1:
        b = bits[0]
        return [(b[0], b[1] ^ 1), b]                  # e_0 = NOT b (a literal), e_1 = b
    k1 = k // 2
    H = ceil_div(G, 1 << k1)
    A = build_dec(c, H, bits[k1:])                    # high part, range [0, H)
    B = build_dec(c, 1 << k1, bits[:k1])              # low part, full range
    out = []
    for v in range(G):
        hi, lo = v >> k1, v & ((1 << k1) - 1)
        if H == 2 and lo >= G - (1 << k1):           # value lo occurs only with hi = 0 inside [0, G)
            out.append(B[lo])
        elif hi == H - 1 and G - (H - 1) * (1 << k1) == 1:   # hi = H - 1 occurs only with lo = 0
            out.append(A[hi])
        else:
            out.append(c.AND(A[hi], B[lo]))
    return out



# ------------------------------------------------------------------------------------------- the scheme
def dims(a, b, m3):
    assert a >= 1 and b >= 1 and m3 >= 2
    m1, m2 = 1 << a, 1 << b
    return m1, m2, m3, m1 * m2 * m3, m1 + m2 + m3, index_width(m3)


def chunks(m, g):
    """Sizes of the consecutive chunks [0, g), [g, 2g), ... of [0, m) (the last one may be shorter)."""
    assert g >= 1
    K = ceil_div(m, g)
    return [g] * (K - 1) + [m - (K - 1) * g]


def counts(a, b, m3, g1, g2):
    """Closed forms of proof.md section 0 (gate counts and stored size; reads are counted in point())."""
    m1, m2, m3, n0, M, c = dims(a, b, m3)
    sA, sB = chunks(m3, g1), chunks(m2, g2)
    K1, K2 = len(sA), len(sB)
    GA = (K1 + 3) * m1 * m2 + (K2 + 1) * m1 * m3 - M
    GP = m1 * m2 * sum((1 << s) - s - 1 for s in sA) + m1 * m3 * sum((1 << r) - r - 1 for r in sB)
    S = m1 * m2 * sum(1 << s for s in sA) + m1 * m3 * sum(1 << r for r in sB)
    GQ = dec_count(m1, a) + dec_count(m2, b) + dec_count(m3, c) + M
    GR = 3 * M - 1
    return dict(GA=GA, GP=GP, S=S, GQ=GQ, GR=GR, K1=K1, K2=K2)


def build_query(c, a, b, m3, idx, z):
    """Query circuit (as in the plain cube): q1 = z (wiring), q2 = z XOR e, e = e1 || e2 || e3 one-hot."""
    m1, m2, m3, n0, M, cc = dims(a, b, m3)
    assert len(idx) == a + b + cc and len(z) == M
    e = build_dec(c, m1, idx[:a]) + build_dec(c, m2, idx[a:a + b]) + build_dec(c, m3, idx[a + b:])
    q2 = [c.XOR(z[t], e[t]) for t in range(M)]
    return list(z), q2, e


def build_prep(c, a, b, m3, g1, g2, x):
    """Preprocessing: x = n0 data literals (cell (al, be, ga) = x[al + m1 be + m1 m2 ga]).
    Returns (TA, TB): TA[cidx][P] is the list of m1 m2 literals of plane A[c][P] at plane position al + m1 be;
    TB[d][Q] the m1 m3 literals of B[d][Q] at position al + m1 ga.  Pattern 0 is the constant 0 plane; a
    one-element pattern is the raw data (wiring); every other pattern P is plane(P without its lowest set bit)
    XOR plane(lowest bit): one XOR gate per plane bit."""
    m1, m2, m3, n0, M, cc = dims(a, b, m3)
    cell = lambda al, be, ga: x[al + m1 * be + m1 * m2 * ga]
    ZERO = (-1, 0)

    def tables(sizes, g, width, bit_of):
        T = []
        for ci, s in enumerate(sizes):
            planes = [[ZERO] * width]
            for P in range(1, 1 << s):
                low = P & -P
                k = low.bit_length() - 1
                rest = P ^ low
                raw = [bit_of(ci * g + k, pos) for pos in range(width)]
                if rest == 0:
                    planes.append(raw)
                else:
                    planes.append([c.XOR(planes[rest][pos], raw[pos]) for pos in range(width)])
            T.append(planes)
        return T

    TA = tables(chunks(m3, g1), g1, m1 * m2, lambda ga, pos: cell(pos % m1, pos // m1, ga))
    TB = tables(chunks(m2, g2), g2, m1 * m3, lambda be, pos: cell(pos % m1, be, pos // m1))
    return TA, TB


def build_answer(c, a, b, m3, g1, g2, q, read):
    """Answer circuit of one server.  q = (t1, t2, t3) (M literals).  read(tab, ci, offset_lits, pos) returns the
    literal of plane position pos of the plane of table tab ('A' or 'B'), chunk ci, whose pattern is the value
    of offset_lits (LSB first): this is one output wire of a read node (section 1 of proof.md).
    Returns the answer D1 || D2 || D3 (M literals)."""
    m1, m2, m3, n0, M, cc = dims(a, b, m3)
    t1, t2, t3 = q[:m1], q[m1:m1 + m2], q[m1 + m2:]

    def xor_chain(terms):
        acc = terms[0]
        for t in terms[1:]:
            acc = c.XOR(acc, t)
        return acc

    sA, sB = chunks(m3, g1), chunks(m2, g2)
    offA = [t3[ci * g1: ci * g1 + s] for ci, s in enumerate(sA)]
    offB = [t2[d * g2: d * g2 + r] for d, r in enumerate(sB)]
    E = {}
    for be in range(m2):
        for al in range(m1):
            p = al + m1 * be
            E[al, be] = xor_chain([read("A", ci, offA[ci], p) for ci in range(len(sA))])
    D1 = [xor_chain([c.AND(E[al, be], t2[be]) for be in range(m2)]) for al in range(m1)]
    D2 = [xor_chain([c.AND(E[al, be], t1[al]) for al in range(m1)]) for be in range(m2)]
    F = {}
    for ga in range(m3):
        for al in range(m1):
            p = al + m1 * ga
            F[al, ga] = xor_chain([read("B", d, offB[d], p) for d in range(len(sB))])
    D3 = [xor_chain([c.AND(F[al, ga], t1[al]) for al in range(m1)]) for ga in range(m3)]
    return D1 + D2 + D3


def build_recon(c, M, e, a1, a2):
    """Reconstruction: out = XOR_t (e_t AND (a1_t XOR a2_t))."""
    terms = [c.AND(e[t], c.XOR(a1[t], a2[t])) for t in range(M)]
    acc = terms[0]
    for t in terms[1:]:
        acc = c.XOR(acc, t)
    return acc


class RCirc(Circ):
    """Circ with read nodes for the joint protocol circuit: ("rd", offset_nodes_lits, plane_lits) outputs
    plane_lits[value of offset] -- the semantics of one output wire of a read node.  Read nodes are not gates."""

    def read(self, offset, plane_lits):
        key = ("rd", tuple(offset), tuple(plane_lits))
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return (self.memo[key], 0)

    def reachable(self, outs):
        seen, st = set(), [o[0] for o in outs if o[0] >= 0]
        while st:
            u = st.pop()
            if u in seen:
                continue
            seen.add(u)
            nd = self.nodes[u]
            if nd[0] == "g":
                st += [nd[2], nd[3]]
            elif nd[0] == "rd":
                st += [l[0] for l in nd[1] + nd[2] if l[0] >= 0]
        return seen


def circuit_sizes(a, b, m3, g1, g2):
    """Build the circuits separately and count their gates (for comparison with counts())."""
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    c = Circ()
    idx = [c.input() for _ in range(a + b + cc)]
    z = [c.input() for _ in range(M)]
    q1, q2, e = build_query(c, a, b, m3, idx, z)
    gq = c.size(q2 + e)
    cp = Circ()
    x = [cp.input() for _ in range(n0)]
    TA, TB = build_prep(cp, a, b, m3, g1, g2, x)
    stored = [l for T in (TA, TB) for planes in T for pl in planes for l in pl]
    gp = cp.size(stored)
    assert len(cp.reachable(stored)) == len(cp.nodes)
    S = len(stored)
    ca = Circ()
    q = [ca.input() for _ in range(M)]
    rd = {}

    def read(tab, ci, off, pos):                 # every read wire is an input of the answer circuit
        k = (tab, ci, pos)
        if k not in rd:
            rd[k] = ca.input()
        return rd[k]

    ans = build_answer(ca, a, b, m3, g1, g2, q, read)
    ga = ca.size(ans)
    assert ga == sum(1 for nd in ca.nodes if nd[0] == "g"), "every answer gate feeds the answer"
    assert all(t3l[0] not in ca.reachable(ans) for t3l in q[m1 + m2:]), "t3 enters only as read offsets"
    c3 = Circ()
    ee = [c3.input() for _ in range(M)]
    a1 = [c3.input() for _ in range(M)]
    a2 = [c3.input() for _ in range(M)]
    gr = c3.size([build_recon(c3, M, ee, a1, a2)])
    assert len(c3.reachable([build_recon(c3, M, ee, a1, a2)])) == len(c3.nodes)
    k = counts(a, b, m3, g1, g2)
    return dict(GA=ga, GP=gp, S=S, GQ=gq, GR=gr, K1=k["K1"], K2=k["K2"]), len(rd)


def build_protocol(a, b, m3, g1, g2):
    """One circuit holding the whole protocol: inputs index, coins z, database x; preprocessing (shared by both
    servers, identical data structures); outputs q2, both answers, the reconstructed bit."""
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    c = RCirc()
    idx = [c.input() for _ in range(a + b + cc)]
    z = [c.input() for _ in range(M)]
    x = [c.input() for _ in range(n0)]
    q1, q2, e = build_query(c, a, b, m3, idx, z)
    TA, TB = build_prep(c, a, b, m3, g1, g2, x)
    T = {"A": TA, "B": TB}

    def reader(tab, ci, off, pos):
        return c.read(off, [pl[pos] for pl in T[tab][ci]])

    ans1 = build_answer(c, a, b, m3, g1, g2, q1, reader)
    ans2 = build_answer(c, a, b, m3, g1, g2, q2, reader)
    out = build_recon(c, M, e, ans1, ans2)
    return c, idx, z, x, q2, ans1, ans2, out


def _gate_eval(t, a, b, mask):
    r = 0
    if t & 1: r |= ~a & ~b
    if t & 2: r |= ~a & b
    if t & 4: r |= a & ~b
    if t & 8: r |= a & b
    return r & mask


def lit_val(val, lit, mask):
    v = 0 if lit[0] < 0 else val[lit[0]]
    return (v ^ (mask if lit[1] else 0)) & mask


def _read_eval(nd, get, mask):
    off, planes = nd[1], nd[2]
    sel = [mask]
    for l in off:                                 # sel[P] = lanes where the offset equals P
        v = (get(l[0]) ^ (mask if l[1] else 0)) & mask if l[0] >= 0 else (mask if l[1] else 0)
        sel = [s & ~v & mask for s in sel] + [s & v for s in sel]
    r = 0
    for P, l in enumerate(planes):
        if l[0] >= 0:
            r |= sel[P] & ((get(l[0]) ^ (mask if l[1] else 0)) & mask)
        elif l[1]:
            r |= sel[P]
    return r


def evaluate_all(c, assign, mask):
    val = dict(assign)
    for u, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[u] = _gate_eval(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "rd":
            val[u] = _read_eval(nd, val.__getitem__, mask)
    return val


def _periodic(unit, period, lanes, mask):
    pat, plen = unit, period
    while plen < lanes:
        pat |= pat << plen
        plen <<= 1
    return pat & mask


def _columns(c, idx, z, x, n0, M, dbs, per_index):
    """Lane layout: lane = (i * len(dbs) + db) * 2^M + z if per_index (index varies across lanes), else
    lane = db * 2^M + z.  Returns (cols, lanes, mask)."""
    nz, nd_ = 1 << M, len(dbs)
    lanes = (n0 if per_index else 1) * nd_ * nz
    mask = (1 << lanes) - 1
    zblock = (1 << nz) - 1
    cols = {}
    for t in range(n0):
        unit = 0
        for L, d in enumerate(dbs):
            if (d >> t) & 1:
                unit |= zblock << (L * nz)
        cols[x[t][0]] = _periodic(unit, nd_ * nz, lanes, mask)
    for bit in range(M):
        step = 1 << bit
        cols[z[bit][0]] = _periodic(((1 << step) - 1) << step, step << 1, lanes, mask)
    if per_index:
        iblock = (1 << (nd_ * nz)) - 1
        for bit, lit in enumerate(idx):
            col = 0
            for i in range(n0):
                if (i >> bit) & 1:
                    col |= iblock << (i * nd_ * nz)
            cols[lit[0]] = col
    return cols, lanes, mask


def protocol_test(a, b, m3, g1, g2, rng, n_random_db=24):
    """Every index i < n0 and every coin vector z, on the zero database, every unit vector and n_random_db random
    databases: the reconstructed bit equals x_i, and q2 = z XOR e.  Returns the number of output checks."""
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    c, idx, z, x, q2, ans1, ans2, out = build_protocol(a, b, m3, g1, g2)
    dbs = [0] + [1 << t for t in range(n0)] + [rng.getrandbits(n0) for _ in range(n_random_db)]
    cols, lanes, mask = _columns(c, idx, z, x, n0, M, dbs, False)
    checks = 0
    for i in range(n0):
        for bit, lit in enumerate(idx):
            cols[lit[0]] = mask if (i >> bit) & 1 else 0
        val = evaluate_all(c, cols, mask)
        assert lit_val(val, out, mask) == cols[x[i][0]], ("wrong output", a, b, m3, g1, g2, i)
        i1, i2, i3 = i % m1, (i // m1) % m2, i // (m1 * m2)
        hot = {i1, m1 + i2, m1 + m2 + i3}
        for t in range(M):
            zt = cols[z[t][0]]
            assert lit_val(val, q2[t], mask) == (zt ^ mask if t in hot else zt), ("q2", a, b, m3, i, t)
        checks += lanes
    return checks


def odc_scan(c, outs, in_cols, mask):
    """Exact single-gate output-level scan: every gate (preprocessing, query, answers, reconstruction) replaced by
    {0, 1, a, NOT a, b, NOT b} (its own inputs) and compared on ALL outputs over all lanes; only the fan-out cone
    is re-evaluated (read nodes re-evaluated when their offset or plane wires change).  Returns removable gates."""
    import heapq
    ref = evaluate_all(c, in_cols, mask)
    out_nodes = {o[0] for o in outs}
    cons = {}
    for u, nd in enumerate(c.nodes):
        deps = []
        if nd[0] == "g":
            deps = [nd[2], nd[3]]
        elif nd[0] == "rd":
            deps = [l[0] for l in nd[1] + nd[2] if l[0] >= 0]
        for v in set(deps):
            cons.setdefault(v, []).append(u)
    bad = []
    for g, nd in enumerate(c.nodes):
        if nd[0] != "g":
            continue
        a_, b_ = ref[nd[2]], ref[nd[3]]
        for rep in (0, mask, a_, ~a_ & mask, b_, ~b_ & mask):
            if rep == ref[g]:
                bad.append(g)
                break
            changed = {g: rep}
            heap = list(cons.get(g, []))
            heapq.heapify(heap)
            done = set()
            while heap:
                u = heapq.heappop(heap)
                if u in done:
                    continue
                done.add(u)
                nd2 = c.nodes[u]
                get = lambda v: changed.get(v, ref[v])
                if nd2[0] == "g":
                    v = _gate_eval(nd2[1], get(nd2[2]), get(nd2[3]), mask)
                else:
                    v = _read_eval(nd2, get, mask)
                if v != ref[u]:
                    changed[u] = v
                    for w_ in cons.get(u, []):
                        heapq.heappush(heap, w_)
            if not (out_nodes & changed.keys()):
                bad.append(g)
                break
    return bad


def protocol_odc(a, b, m3, g1, g2, rng, exhaustive_db):
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    c, idx, z, x, q2, ans1, ans2, out = build_protocol(a, b, m3, g1, g2)
    if exhaustive_db:
        dbs = list(range(1 << n0))
    else:
        dbs = [0, (1 << n0) - 1] + [1 << t for t in range(n0)] + [rng.getrandbits(n0) for _ in range(16)]
    cols, lanes, mask = _columns(c, idx, z, x, n0, M, dbs, True)
    outs = list(q2) + list(ans1) + list(ans2) + [out]
    return odc_scan(c, outs, cols, mask)


# ------------------------------------------------------------------------------------------------- layout
def layout(a, b, m3, g1, g2, beta=W):
    """Block layout of DS_j (section 1 of proof.md) for block size beta (beta = w in the theorem; the gate-level
    circuits do not depend on beta).  Returns (read_nodes, total_blocks): read node = (table, chunk, j, base, s),
    whose address is base + (value of the chunk's s query bits)."""
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    assert (m1 * m2) % beta == 0 and (m1 * m3) % beta == 0
    J1, J2 = m1 * m2 // beta, m1 * m3 // beta
    reads, base = [], 0
    for tab, sizes, J in (("A", chunks(m3, g1), J1), ("B", chunks(m2, g2), J2)):
        for ci, s in enumerate(sizes):
            for j in range(J):
                reads.append((tab, ci, j, base + j * (1 << s), s))
            base += J * (1 << s)
    return reads, base


def layout_test(a, b, m3, g1, g2, beta, rng):
    """Materialise DS_j as a flat bit array for a random database, and check for every read node and every offset
    value P that block base + P holds exactly plane positions [j beta, (j+1) beta) of plane (table, chunk, P);
    that read addresses of different read nodes never coincide; that every block is read by some (node, P)
    (so every stored bit is read on some execution); and that S = beta * total_blocks = counts()['S']."""
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    x = [rng.getrandbits(1) for _ in range(n0)]
    cell = lambda al, be, ga: x[al + m1 * be + m1 * m2 * ga]

    def planeA(ci, P, pos):
        al, be = pos % m1, pos // m1
        return sum(cell(al, be, ci * g1 + k) for k in range(g1) if (P >> k) & 1) & 1

    def planeB(d, Q, pos):
        al, ga = pos % m1, pos // m1
        return sum(cell(al, d * g2 + k, ga) for k in range(g2) if (Q >> k) & 1) & 1

    reads, nblocks = layout(a, b, m3, g1, g2, beta)
    DS = [None] * (nblocks * beta)
    for tab, ci, j, base, s in reads:             # the preprocessing writes plane bits at these positions
        for P in range(1 << s):
            for k in range(beta):
                pos = j * beta + k
                DS[(base + P) * beta + k] = planeA(ci, P, pos) if tab == "A" else planeB(ci, P, pos)
    assert None not in DS, "every stored position is written by exactly the layout"
    seen = set()
    for tab, ci, j, base, s in reads:
        for P in range(1 << s):
            blk = base + P
            assert 0 <= blk < nblocks and blk not in seen
            seen.add(blk)
            for k in range(beta):
                pos = j * beta + k
                want = planeA(ci, P, pos) if tab == "A" else planeB(ci, P, pos)
                assert DS[blk * beta + k] == want
    assert len(seen) == nblocks and nblocks * beta == counts(a, b, m3, g1, g2)["S"]
    return len(reads)


def listed_layout_check(a, b, m3, g1, g2):
    """For the listed point (beta = w): per-chunk block ranges are disjoint, consecutive and end at S / w."""
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    J1, J2 = m1 * m2 // W, m1 * m3 // W
    base, R = 0, 0
    for sizes, J in ((chunks(m3, g1), J1), (chunks(m2, g2), J2)):
        for s in sizes:
            base += J * (1 << s)                  # reads of this chunk address [old base, base)
            R += J
    k = counts(a, b, m3, g1, g2)
    assert base * W == k["S"] and R == k["K1"] * J1 + k["K2"] * J2
    return R, base


SMALL = [(1, 1, 2, 1, 1), (1, 1, 2, 2, 1), (1, 1, 3, 2, 1), (1, 1, 3, 1, 2), (1, 2, 3, 2, 3), (2, 1, 3, 3, 1),
         (1, 1, 5, 2, 2), (1, 1, 5, 3, 1), (2, 2, 3, 2, 3), (1, 2, 5, 4, 2), (2, 1, 6, 4, 2), (1, 1, 7, 3, 2),
         (1, 2, 4, 5, 4), (2, 1, 2, 2, 2)]
ODC_CASES = [((1, 1, 2, 1, 1), True), ((1, 1, 2, 2, 1), True), ((1, 1, 2, 2, 2), True), ((1, 1, 3, 2, 1), False),
             ((1, 1, 3, 1, 2), False), ((2, 1, 3, 2, 1), False), ((1, 2, 3, 2, 3), False), ((1, 1, 5, 3, 2), False),
             ((1, 1, 5, 2, 1), False), ((2, 2, 2, 2, 3), False), ((1, 1, 7, 3, 2), False)]
COUNT_ONLY = [(2, 2, 9, 4, 3), (3, 1, 17, 5, 1), (2, 2, 37, 6, 2), (3, 3, 2, 2, 5), (2, 3, 11, 11, 8)]


def small_case_test():
    rng = random.Random(20261231)
    checks = 0
    for p in SMALL:
        got, _ = circuit_sizes(*p)
        assert got == counts(*p), (p, got, counts(*p))
        checks += protocol_test(*p, rng)
    for p in COUNT_ONLY:
        got, _ = circuit_sizes(*p)
        assert got == counts(*p), (p, got, counts(*p))
    lay = 0
    for p, beta in [((1, 1, 2, 1, 1), 2), ((1, 1, 3, 2, 1), 2), ((2, 1, 3, 2, 1), 4), ((2, 2, 5, 3, 3), 4),
                    ((3, 1, 6, 4, 1), 8), ((2, 2, 7, 3, 5), 4), ((1, 2, 4, 3, 4), 2)]:
        lay += layout_test(*p, beta, rng)
    R, nb = listed_layout_check(PT["a"], PT["b"], PT["m3"], PT["g1"], PT["g2"])
    assert R == point()["servers"][0]["R"]
    odc = []
    for p, ex in ODC_CASES:
        bad = protocol_odc(*p, rng, ex)
        assert not bad, ("removable gate", p, bad[:5])
        odc.append(list(p) + ["all databases" if ex else "zero/ones/unit/16 random databases"])
    return {"protocol_cases": len(SMALL), "output_checks": checks, "count_cases": len(SMALL) + len(COUNT_ONLY),
            "layout_read_nodes_checked": lay, "listed_blocks": nb,
            "odc_scanned": odc}


# ------------------------------------------------------------------------------------------- native point
PT = dict(a=21, b=21, m3=2273737, g1=13, g2=12)     # n0 = 2^42 * 2273737 >= 10^19


def point(a=PT["a"], b=PT["b"], m3=PT["m3"], g1=PT["g1"], g2=PT["g2"]):
    m1, m2, m3, n0, M, cc = dims(a, b, m3)
    assert (m1 * m2) % W == 0 and (m1 * m3) % W == 0, "layout needs w | m1 m2 and w | m1 m3"
    k = counts(a, b, m3, g1, g2)
    R = k["K1"] * (m1 * m2 // W) + k["K2"] * (m1 * m3 // W)
    srv = dict(S=k["S"], R=R, B=R, U=R * W, GA=k["GA"], GP=k["GP"], Cq=M, Ca=M)
    return dict(family="cube-pir-d3-subset-tables", params=dict(a=a, b=b, m3=m3, g1=g1, g2=g2), n0=n0,
                servers=[dict(srv), dict(srv)], GQ=k["GQ"], GR=k["GR"], kc="perfect", kp="perfect")


def native_points(grid_sizes=None, cap=None, w=W):
    return [point()]


def _fmt(p, pid):
    f = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    s1, s2 = p["servers"]
    return {"id": pid, "n0": str(p["n0"]), "s1": [str(s1[k]) for k in f], "s2": [str(s2[k]) for k in f],
            "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p"}


def scores_pad(p):
    s = p["servers"]
    return dict(W=max(W * v["R"] + v["GA"] for v in s), S=max(v["S"] for v in s),
                C=max(v["Cq"] + v["Ca"] for v in s), L=p["GQ"] + p["GR"], P=max(v["S"] + v["GP"] for v in s))


def _yukon_entrypoint():
    import json, sys
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 19}
    mode = req.get("mode")
    if mode == "small_case_test":
        print(json.dumps({"mode": "small_case_test", "passed": True, **small_case_test()}))
    elif mode == "size":
        k = int(req.get("k", 19))
        p = point()
        assert p["n0"] >= 10 ** k
        pid = "cubeT%d_%d_%d_g%d_%d" % (PT["a"], PT["b"], PT["m3"], PT["g1"], PT["g2"])
        print(json.dumps({"mode": "size", "k": k, "count": 1, "pts": [_fmt(p, pid)],
                          "conversion": {"kind": "pad", "x": pid, "y": "", "a": "1", "b": "1"},
                          "scores": {ax: str(v) for ax, v in scores_pad(p).items()}}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
