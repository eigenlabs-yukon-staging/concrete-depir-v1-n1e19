"""Cost script: split download at the storage floor (rules.md revision 6.4).

Standard library only, exact integers, deterministic.  It evaluates exactly the expressions of the cost theorem in
proof.md (section 0) and lists the native point of the submission.

Scheme (proof.md section 1).  Database x of N = n0 bits, N >= 3.  h1 = ceil(N/2), h2 = floor(N/2).
  Server 1 stores x[0, h1), server 2 stores x[h1, N) (raw, bit t of DS_j at position t).
  Queries are empty (C_q = 0).  Server j reads every block of DS_j at constant addresses 0..ceil(h_j/w)-1 and
  sends its h_j stored bits.  The client concatenates a_1 || a_2 = x (wiring) and selects bit i with the
  selector circuit SEL(N, l) of proof.md section 4 (a range-aware decoder / AND-OR / multiplexer-tree circuit).

Per server j:  S = h_j, R = B = ceil(h_j / w), U = h_j, GA = 0, GP = 0, Cq = 0, Ca = h_j.
Client:        GQ = 0,  GR = G_SEL(N, l)  (closed form sel_count below; also built gate by gate for small N).
Errors:        perfect correctness, perfect privacy.

G_SEL(N, l), for an integer l with 1 <= l and 2^l < N, with lw = ceil(log2 N), G = ceil(N / 2^l):
    G_SEL = (N - f) + (N - 2^l) + dec(G, lw - l) + 3 (2^l - 1),   f = [G = 2] (2^(l+1) - N),
    dec(G, 1) = 0  (G = 2);   for k >= 2, k1 = floor(k/2), k2 = k - k1, H = ceil(G / 2^k1):
    dec(G, k) = (G - [H = 2] (2^(k1+1) - G) - [G - (H-1) 2^k1 = 1]) + dec(H, k2) + dec(2^k1, k1).
"""
import random

W = 32768


def ceil_div(a, b):
    return -(-a // b)


def index_width(n):
    """ell = ceil(log2 n) wires for the index (rules section 3); n >= 2 here."""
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


def sel_count(N, l):
    """Gates of SEL(N, l): select bit i of N data bits, for every index i in [0, N)."""
    assert N >= 3 and l >= 1 and (1 << l) < N
    lw = index_width(N)
    G = ceil_div(N, 1 << l)
    f = (2 << l) - N if G == 2 else 0
    return (N - f) + (N - (1 << l)) + dec_count(G, lw - l) + 3 * ((1 << l) - 1)


def best_l(N):
    """The split l used for the listed point: the smallest l minimising sel_count(N, l)."""
    lw = index_width(N)
    cands = [l for l in range(1, lw) if (1 << l) < N]
    return min(cands, key=lambda l: (sel_count(N, l), l))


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


def build_sel(N, l):
    """SEL(N, l).  Returns (circuit, index literals (LSB first), data literals, output literal)."""
    assert N >= 3 and l >= 1 and (1 << l) < N
    c = Circ()
    lw = index_width(N)
    idx = [c.input() for _ in range(lw)]
    x = [c.input() for _ in range(N)]
    G = ceil_div(N, 1 << l)
    e = build_dec(c, G, idx[l:])                      # e_h = [i >> l == h]
    y = []
    for j in range(1 << l):                           # y_j = OR_h (x[h 2^l + j] AND e_h)
        hs = [h for h in range(G) if h * (1 << l) + j < N]
        if len(hs) == 1:                              # only h = 0 is possible when i mod 2^l = j
            y.append(x[j])
            continue
        acc = None
        for h in hs:
            t = c.AND(x[h * (1 << l) + j], e[h])
            acc = t if acc is None else c.OR(acc, t)
        y.append(acc)
    level = y                                         # multiplexer tree on the low l index bits, LSB first
    for b in range(l):
        level = [c.MUX(idx[b], level[2 * a], level[2 * a + 1]) for a in range(len(level) // 2)]
    assert len(level) == 1
    return c, idx, x, level[0]


# ------------------------------------------------------------------------------------- bit-sliced evaluation
def evaluate(c, assign, out, mask):
    """assign: node -> lane bitmask for the inputs.  Returns the lane bitmask of the output literal."""
    val = dict(assign)
    for u, nd in enumerate(c.nodes):
        if nd[0] != "g":
            continue
        t, a, b = nd[1], val[nd[2]], val[nd[3]]
        r = 0
        if t & 1: r |= ~a & ~b
        if t & 2: r |= ~a & b
        if t & 4: r |= a & ~b
        if t & 8: r |= a & b
        val[u] = r & mask
    v = val[out[0]] if out[0] >= 0 else 0
    return (v ^ (mask if out[1] else 0)) & mask


def check_sel(N, l, rng, exhaustive_db):
    """Functional test of SEL(N, l) on every index i < N.  Returns the number of output checks."""
    c, idx, x, out = build_sel(N, l)
    assert c.size([out]) == sel_count(N, l), (N, l, c.size([out]), sel_count(N, l))
    assert len(c.reachable([out])) == len(c.nodes), "every node feeds the output"
    if exhaustive_db:                                 # lanes: every database x in {0,1}^N
        lanes = 1 << N
        dbs = None
    else:                                             # lanes: 0, all-ones, every unit vector and its complement,
        dbs = [0, (1 << N) - 1]                       # and 64 random databases
        dbs += [1 << t for t in range(N)] + [((1 << N) - 1) ^ (1 << t) for t in range(N)]
        dbs += [rng.getrandbits(N) for _ in range(64)]
        lanes = len(dbs)
    mask = (1 << lanes) - 1
    xcols = []
    for t in range(N):
        if dbs is None:                               # lane L holds database L: bit t of L
            step = 1 << t
            pat, plen = ((1 << step) - 1) << step, step << 1
            while plen < lanes:
                pat |= pat << plen
                plen <<= 1
            xcols.append(pat & mask)
        else:
            col = 0
            for L, d in enumerate(dbs):
                if (d >> t) & 1:
                    col |= 1 << L
            xcols.append(col)
    checks = 0
    for i in range(N):
        assign = {x[t][0]: xcols[t] for t in range(N)}
        for b, lit in enumerate(idx):
            assign[lit[0]] = mask if (i >> b) & 1 else 0
        got = evaluate(c, assign, out, mask)
        assert got == xcols[i], (N, l, i)
        checks += lanes
    return checks


def odc_scan_sel(N, l):
    """Exact single-gate output-level scan over ALL valid executions (every i < N, every x in {0,1}^N):
    each gate is tried with replacements {0, 1, a, NOT a, b, NOT b} (a, b its own inputs).  Returns #removable."""
    c, idx, x, out = build_sel(N, l)
    lw = len(idx)
    vecs = N << N                                     # lane = i * 2^N + database
    mask = (1 << vecs) - 1
    assign = {}
    for t in range(N):
        step = 1 << t
        pat, plen = ((1 << step) - 1) << step, step << 1
        while plen < vecs:
            pat |= pat << plen
            plen <<= 1
        assign[x[t][0]] = pat & mask
    block = (1 << (1 << N)) - 1
    for b in range(lw):
        col = 0
        for i in range(N):
            if (i >> b) & 1:
                col |= block << (i << N)
        assign[idx[b][0]] = col
    ref = evaluate(c, assign, out, mask)
    removable = 0
    for g, nd in enumerate(c.nodes):
        if nd[0] != "g":
            continue
        for rep in ("0", "1", "a", "na", "b", "nb"):
            nodes_saved = c.nodes[g]
            val = dict(assign)
            for u, nd2 in enumerate(c.nodes):
                if nd2[0] != "g":
                    continue
                if u == g:
                    a_, b_ = val[nd2[2]], val[nd2[3]]
                    val[u] = {"0": 0, "1": mask, "a": a_, "na": ~a_ & mask, "b": b_, "nb": ~b_ & mask}[rep]
                    continue
                t, a_, b_ = nd2[1], val[nd2[2]], val[nd2[3]]
                r = 0
                if t & 1: r |= ~a_ & ~b_
                if t & 2: r |= ~a_ & b_
                if t & 4: r |= a_ & ~b_
                if t & 8: r |= a_ & b_
                val[u] = r & mask
            v = val[out[0]] ^ (mask if out[1] else 0)
            if (v & mask) == ref:
                removable += 1
            c.nodes[g] = nodes_saved
    return removable


def small_case_test():
    """Builds SEL(N, l) for every N in 3..80 and every admissible l, checks the built gate count against the
    closed form, checks the output against x_i for every index (exhaustively over all databases for N <= 12,
    otherwise on 2N + 66 databases incl. all unit vectors), and runs the single-gate ODC scan for N <= 12."""
    rng = random.Random(20261231)
    checks = 0
    cases = 0
    for N in range(3, 81):
        lw = index_width(N)
        for l in range(1, lw):
            if (1 << l) >= N:
                continue
            checks += check_sel(N, l, rng, exhaustive_db=(N <= 12))
            cases += 1
            if N <= 12:
                assert odc_scan_sel(N, l) == 0, ("removable gate", N, l)
    # The closed form is also cross-checked on larger built instances (structural count only).
    for N in (1000, 4097, 5000, 65537, 100000):
        for l in sorted({1, 2, best_l(N), index_width(N) - 1}):
            c, idx, x, out = build_sel(N, l)
            assert c.size([out]) == sel_count(N, l)
            cases += 1
    return {"cases": cases, "output_checks": checks}


# ------------------------------------------------------------------------------------------- native points
def point(N):
    h1, h2 = ceil_div(N, 2), N // 2
    l = best_l(N)
    servers = []
    for h in (h1, h2):
        R = ceil_div(h, W)
        servers.append(dict(S=h, R=R, B=R, U=h, GA=0, GP=0, Cq=0, Ca=h))
    return dict(family="split-download", params=dict(n0=N, l=l), n0=N, servers=servers,
                GQ=0, GR=sel_count(N, l), kc="perfect", kp="perfect")


GRID = {k: 10 ** k for k in range(9, 25)}


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(10 ** 19)]


def _fmt(p, pid):
    s1, s2 = p["servers"]
    f = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    return {"id": pid, "n0": str(p["n0"]),
            "s1": [str(s1[k]) for k in f], "s2": [str(s2[k]) for k in f],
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
        res = small_case_test()
        print(json.dumps({"mode": "small_case_test", "passed": True, **res}))
    elif mode == "size":
        k = int(req.get("k", 19))
        p = point(10 ** k)
        sc = scores_pad(p)
        print(json.dumps({"mode": "size", "k": k, "count": 1, "l": p["params"]["l"],
                          "pts": [_fmt(p, "split1e%d" % k)],
                          "conversion": {"kind": "pad", "x": "split1e%d" % k, "y": "", "a": "1", "b": "1"},
                          "scores": {a: str(v) for a, v in sc.items()}}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
