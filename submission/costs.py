"""Cost script: two-server cube PIR (CGKS, d = 3, covering by 000/111) with power-of-two side lengths
(rules.md revision 6.4).

Standard library only, exact integers, deterministic.  It evaluates exactly the expressions of the cost theorem in
proof.md (section 0), lists the native point, and builds every circuit gate by gate at small parameters.

Parameters: integers a >= 1, b >= 1, m3 >= 2.  m1 = 2^a, m2 = 2^b, n0 = m1 m2 m3, M = m1 + m2 + m3,
c = ceil(log2 m3), ell = a + b + c index wires.  Index i = i1 + m1 i2 + m1 m2 i3 (i1 = low a bits, i2 = next b
bits, i3 = top c bits, i3 < m3), cell x[i1, i2, i3] = x_i.
Per server (both identical):
    S = n0, R = B = ceil(n0 / w), U = n0, GA = 4 n0 + 4 m1 m2 - M, GP = 0, Cq = M, Ca = M.
Client:
    GQ = dec(m1, a) + dec(m2, b) + dec(m3, c) + M,     GR = 3 M - 1,
where dec(G, k) is the exact size of the range-aware one-hot decoder DEC(G, k) (dec_count below).
Errors: perfect correctness, perfect privacy.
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


def counts(a, b, m3):
    """Closed forms of proof.md section 0."""
    m1, m2, m3, n0, M, c = dims(a, b, m3)
    GA = 4 * n0 + 4 * m1 * m2 - M
    GQ = dec_count(m1, a) + dec_count(m2, b) + dec_count(m3, c) + M
    GR = 3 * M - 1
    return dict(GA=GA, GQ=GQ, GR=GR)


def build_query(c, a, b, m3, idx, z):
    """Query circuit: idx = ell index literals (LSB first), z = M coin literals.
    Returns (q1, q2, state e).  q1 = z (wiring), q2 = z XOR e, e = e1 || e2 || e3 (one-hot of i1, i2, i3)."""
    m1, m2, m3, n0, M, cc = dims(a, b, m3)
    assert len(idx) == a + b + cc and len(z) == M
    e = build_dec(c, m1, idx[:a]) + build_dec(c, m2, idx[a:a + b]) + build_dec(c, m3, idx[a + b:])
    q2 = [c.XOR(z[t], e[t]) for t in range(M)]
    return list(z), q2, e


def build_answer(c, a, b, m3, q, x):
    """Answer circuit of one server: q = (t1, t2, t3) (M literals), x = n0 data literals (cell (al, be, ga) is
    x[al + m1 be + m1 m2 ga]).  Returns the answer D1 || D2 || D3 (M literals)."""
    m1, m2, m3, n0, M, cc = dims(a, b, m3)
    t1, t2, t3 = q[:m1], q[m1:m1 + m2], q[m1 + m2:]
    cell = lambda al, be, ga: x[al + m1 * be + m1 * m2 * ga]

    def xor_chain(terms):
        acc = terms[0]
        for t in terms[1:]:
            acc = c.XOR(acc, t)
        return acc

    E = {}
    for al in range(m1):
        for be in range(m2):
            E[al, be] = xor_chain([c.AND(cell(al, be, ga), t3[ga]) for ga in range(m3)])
    D1 = [xor_chain([c.AND(E[al, be], t2[be]) for be in range(m2)]) for al in range(m1)]
    D2 = [xor_chain([c.AND(E[al, be], t1[al]) for al in range(m1)]) for be in range(m2)]
    u = {(al, be): c.AND(t1[al], t2[be]) for al in range(m1) for be in range(m2)}
    D3 = [xor_chain([c.AND(cell(al, be, ga), u[al, be]) for be in range(m2) for al in range(m1)])
          for ga in range(m3)]
    return D1 + D2 + D3


def build_recon(c, M, e, a1, a2):
    """Reconstruction: out = XOR_t (e_t AND (a1_t XOR a2_t)), as M XOR + M AND + (M - 1) XOR gates."""
    terms = [c.AND(e[t], c.XOR(a1[t], a2[t])) for t in range(M)]
    acc = terms[0]
    for t in terms[1:]:
        acc = c.XOR(acc, t)
    return acc


def circuit_sizes(a, b, m3):
    """Build the three circuits separately and count their gates (for comparison with counts())."""
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    c = Circ()
    idx = [c.input() for _ in range(a + b + cc)]
    z = [c.input() for _ in range(M)]
    q1, q2, e = build_query(c, a, b, m3, idx, z)
    gq = c.size(q2 + e)                      # q1 = z and e's literals are wiring; every gate feeds q2
    c2 = Circ()
    q = [c2.input() for _ in range(M)]
    x = [c2.input() for _ in range(n0)]
    ans = build_answer(c2, a, b, m3, q, x)
    ga = c2.size(ans)
    assert len(c2.reachable(ans)) == len(c2.nodes)
    c3 = Circ()
    ee = [c3.input() for _ in range(M)]
    a1 = [c3.input() for _ in range(M)]
    a2 = [c3.input() for _ in range(M)]
    out = build_recon(c3, M, ee, a1, a2)
    gr = c3.size([out])
    assert len(c3.reachable([out])) == len(c3.nodes)
    return dict(GA=ga, GQ=gq, GR=gr)


def build_protocol(a, b, m3):
    """One circuit holding the whole protocol for the joint tests: inputs index, coins z, database x;
    outputs q1, q2, both answers, the state e and the reconstructed bit."""
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    c = Circ()
    idx = [c.input() for _ in range(a + b + cc)]
    z = [c.input() for _ in range(M)]
    x = [c.input() for _ in range(n0)]
    q1, q2, e = build_query(c, a, b, m3, idx, z)
    ans1 = build_answer(c, a, b, m3, q1, x)
    ans2 = build_answer(c, a, b, m3, q2, x)
    out = build_recon(c, M, e, ans1, ans2)
    return c, idx, z, x, q2, ans1, ans2, out


def _gate_eval(t, a, b, mask):
    r = 0
    if t & 1: r |= ~a & ~b
    if t & 2: r |= ~a & b
    if t & 4: r |= a & ~b
    if t & 8: r |= a & b
    return r & mask


def evaluate_all(c, assign, mask):
    val = dict(assign)
    for u, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[u] = _gate_eval(nd[1], val[nd[2]], val[nd[3]], mask)
    return val


def lit_val(val, lit, mask):
    return (val[lit[0]] ^ (mask if lit[1] else 0)) & mask


def protocol_test(a, b, m3, rng, n_random_db=24):
    """Every index i < n0 and every coin vector z in {0,1}^M, on the zero database, every unit vector, and
    n_random_db random databases: the reconstructed bit equals x_i.  Also checks q2 = z XOR e with e the
    one-hot of (i1, i2, i3).  Returns the number of output checks."""
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    c, idx, z, x, q2, ans1, ans2, out = build_protocol(a, b, m3)
    dbs = [0] + [1 << t for t in range(n0)] + [rng.getrandbits(n0) for _ in range(n_random_db)]
    nz = 1 << M
    lanes = len(dbs) * nz                     # lane = db_index * 2^M + z
    mask = (1 << lanes) - 1
    zblock = (1 << nz) - 1
    assign = {}
    for t in range(n0):
        col = 0
        for L, d in enumerate(dbs):
            if (d >> t) & 1:
                col |= zblock << (L * nz)
        assign[x[t][0]] = col
    for bit in range(M):
        step = 1 << bit
        pat, plen = ((1 << step) - 1) << step, step << 1
        while plen < lanes:
            pat |= pat << plen
            plen <<= 1
        assign[z[bit][0]] = pat & mask
    checks = 0
    for i in range(n0):
        for bit, lit in enumerate(idx):
            assign[lit[0]] = mask if (i >> bit) & 1 else 0
        val = evaluate_all(c, assign, mask)
        got = lit_val(val, out, mask)
        want = assign[x[i][0]]
        assert got == want, ("wrong output", a, b, m3, i)
        i1, i2, i3 = i % m1, (i // m1) % m2, i // (m1 * m2)
        hot = {i1, m1 + i2, m1 + m2 + i3}
        for t in range(M):
            zt = assign[z[t][0]]
            assert lit_val(val, q2[t], mask) == (zt ^ mask if t in hot else zt), ("q2", a, b, m3, i, t)
        checks += lanes
    return checks


def odc_scan(c, outs, in_cols, mask):
    """Exact single-gate output-level scan: every gate replaced by {0, 1, a, NOT a, b, NOT b} (its own inputs),
    compared on ALL outputs over all lanes of in_cols (only the fan-out cone is re-evaluated; nodes are stored in
    topological order).  Returns the list of removable gates."""
    ref = evaluate_all(c, in_cols, mask)
    out_nodes = {o[0] for o in outs}
    bad = []
    for g, nd in enumerate(c.nodes):
        if nd[0] != "g":
            continue
        a_, b_ = ref[nd[2]], ref[nd[3]]
        for rep in (0, mask, a_, ~a_ & mask, b_, ~b_ & mask):
            if rep == ref[g]:                 # the gate equals the replacement on every lane
                bad.append(g)
                break
            changed = {g: rep}
            for u in range(g + 1, len(c.nodes)):
                nd2 = c.nodes[u]
                if nd2[0] != "g" or (nd2[2] not in changed and nd2[3] not in changed):
                    continue
                v = _gate_eval(nd2[1], changed.get(nd2[2], ref[nd2[2]]), changed.get(nd2[3], ref[nd2[3]]), mask)
                if v != ref[u]:
                    changed[u] = v
            if not (out_nodes & changed.keys()):
                bad.append(g)
                break
    return bad


def protocol_odc(a, b, m3, rng, exhaustive_db):
    """Single-gate ODC scan of the joint protocol circuit (query, both answers, reconstruction) over every index,
    every coin vector and every database (exhaustive_db) or the zero/unit/random databases."""
    m1, m2, m3_, n0, M, cc = dims(a, b, m3)
    c, idx, z, x, q2, ans1, ans2, out = build_protocol(a, b, m3)
    if exhaustive_db:
        dbs = list(range(1 << n0))
    else:
        dbs = [0, (1 << n0) - 1] + [1 << t for t in range(n0)] + [rng.getrandbits(n0) for _ in range(16)]
    nz, nd_ = 1 << M, len(dbs)
    lanes = n0 * nd_ * nz                     # lane = (i * len(dbs) + db_index) * 2^M + z
    mask = (1 << lanes) - 1

    def periodic(unit, period):               # repeat the period-bit pattern `unit` over all lanes
        pat, plen = unit, period
        while plen < lanes:
            pat |= pat << plen
            plen <<= 1
        return pat & mask

    zblock = (1 << nz) - 1
    cols = {}
    for t in range(n0):
        unit = 0
        for L, d in enumerate(dbs):
            if (d >> t) & 1:
                unit |= zblock << (L * nz)
        cols[x[t][0]] = periodic(unit, nd_ * nz)
    for bit in range(M):
        step = 1 << bit
        cols[z[bit][0]] = periodic(((1 << step) - 1) << step, step << 1)
    iblock = (1 << (nd_ * nz)) - 1
    for bit, lit in enumerate(idx):
        col = 0
        for i in range(n0):
            if (i >> bit) & 1:
                col |= iblock << (i * nd_ * nz)
        cols[lit[0]] = col
    outs = list(q2) + list(ans1) + list(ans2) + [out]
    return odc_scan(c, outs, cols, mask)


SMALL = [(1, 1, 2), (1, 1, 3), (1, 2, 3), (2, 1, 2), (2, 1, 3), (1, 1, 5), (2, 2, 3), (1, 2, 5), (2, 1, 6),
         (1, 1, 7)]


def small_case_test():
    rng = random.Random(20261231)
    checks = 0
    for (a, b, m3) in SMALL:
        assert circuit_sizes(a, b, m3) == counts(a, b, m3), (a, b, m3)
        checks += protocol_test(a, b, m3, rng)
    # gate counts of larger built instances (answer circuit up to n0 = 2^4 * 37)
    for (a, b, m3) in [(2, 2, 9), (3, 1, 17), (2, 2, 37), (3, 3, 2)]:
        assert circuit_sizes(a, b, m3) == counts(a, b, m3), (a, b, m3)
    odc = []
    for (a, b, m3), ex in [((1, 1, 2), True), ((1, 1, 3), False), ((2, 1, 3), False), ((1, 2, 3), False),
                          ((1, 1, 5), False), ((2, 2, 2), False), ((1, 1, 7), False)]:
        bad = protocol_odc(a, b, m3, rng, ex)
        assert not bad, ("removable gate", a, b, m3, bad[:5])
        odc.append([a, b, m3, "all databases" if ex else "zero/ones/unit/16 random databases"])
    return {"protocol_cases": len(SMALL), "output_checks": checks, "odc_scanned": odc}


# ------------------------------------------------------------------------------------------- native point
A_LIST, B_LIST, M3_LIST = 21, 21, 2273737     # n0 = 2^42 * 2273737 >= 10^19


def point(a=A_LIST, b=B_LIST, m3=M3_LIST):
    m1, m2, m3, n0, M, cc = dims(a, b, m3)
    k = counts(a, b, m3)
    R = ceil_div(n0, W)
    srv = dict(S=n0, R=R, B=R, U=n0, GA=k["GA"], GP=0, Cq=M, Ca=M)
    return dict(family="cube-pir-d3", params=dict(a=a, b=b, m3=m3), n0=n0, servers=[dict(srv), dict(srv)],
                GQ=k["GQ"], GR=k["GR"], kc="perfect", kp="perfect")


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
        pid = "cube%d_%d_%d" % (A_LIST, B_LIST, M3_LIST)
        print(json.dumps({"mode": "size", "k": k, "count": 1, "pts": [_fmt(p, pid)],
                          "conversion": {"kind": "pad", "x": pid, "y": "", "a": "1", "b": "1"},
                          "scores": {ax: str(v) for ax, v in scores_pad(p).items()}}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
