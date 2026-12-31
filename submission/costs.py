"""Cost script: FDH -- half-cube finite-difference PIR (m = 2D - 1) -- in nominated direct sums with split download
and with itself, rules.md revision 6.4.

Part I is the split-download theorem (server 1 stores x[0, ceil(N/2)), server 2 the rest; empty queries; the client
selects bit i with the range-aware selector SEL(N, l)).  Part II is the challenge starter's finite-difference theorem,
whose code (query circuit, zeta transform) is unchanged below.  Part III is the new FDH(D) scheme, m = 2D - 1: exactly
one of y, NOT y has weight >= D, so each server stores only the heavy points f(y), |y| >= D, in 2^(m-1) blocks at
address alpha(y) = (y_i XOR NOT y_{m-1})_{i < m-1}; reads that land on a light point return the complement's block,
and the client drops them with weight predicates.  See proof.md.
"""
"""Cost script of the starter submission: finite differences with 4 KiB records (rules.md revision 6.4).

Standard library only, exact integers, deterministic. It evaluates exactly the expressions of the cost theorem in
proof.md (§5) and lists the native points of the submission. G_Q is a procedure-defined count (rules §3, §8): the
gates of the query circuit that build_query constructs. small_case_test() evaluates that same circuit on every input
at small parameters against a direct computation of what proof.md §4.3 says it computes.

Parameters: m (number of variables), D (odd degree, 3 <= D <= m/2), k = w = 32768 copies.
    r = (D - 1) / 2,  V(m, r) = sum_{s <= r} C(m, s)
    n0 = w C(m, D)
    per server (both identical):
      S = w 2^m,  R = B = V(m, r),  U = w V(m, r),  GA = m,  GP = w Z(m, D),  Cq = m,  Ca = w V(m, r)
    client:
      GQ = Q(m, D)                                       (index unranking plus m XORs, §4.3; counted by build_query)
      GR = sum_{s=2..r} C(m, s) + w (4 V(m, r) - 3) + 3 (w - 1)
    errors: perfect correctness, perfect privacy.
"""
from itertools import combinations
import random
from math import comb

W = 32768

def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    """Gates of the subset zeta transform from the degree-D layer (§4.1)."""
    return sum(comb(m - p - 1, t - 1) * (2 ** p - V(p, D - t))
               for p in range(m) for t in range(1, min(D, m - p) + 1))


# ----------------------------------------------------------------------------- query circuit, counted exactly
# Gate-level builder (identical to the challenge's reference builder): any function of at most two input bits
# costs 1; wires, fan-out and constants are free; constants are folded and identical gates merged.
ZERO, ONE = -1, -2          # constant nodes


class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

    # ----- construction -------------------------------------------------------------------------------
    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:                  # reduce to a function of one wire
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)        # a = NOT x, b = x
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)        # a = x, b = NOT x
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:                                       # canonical order: swap arguments
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):   # depends on one argument only
            if table == 0b1100: return a                          # f = x
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    # ----- measurement ----------------------------------------------------------------------------------
    def size(self, outputs):
        """Gates reachable from the outputs (unused gates are not part of the circuit)."""
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]


def bits_of(value, width):
    return [(value >> p) & 1 for p in range(width)]          # least significant first


def from_bits(bits):
    return sum(b << p for p, b in enumerate(bits))


def add_constant(c, x, const, width):
    """x (list of wires, LSB first) + const mod 2^width; returns (sum wires, carry out wire)."""
    carry, out = ZERO, []
    for p in range(width):
        k = (const >> p) & 1
        xp = x[p] if p < len(x) else ZERO
        if k == 0:
            out.append(c.XOR(xp, carry)); carry = c.AND(xp, carry)
        else:
            out.append(c.XNOR(xp, carry)); carry = c.OR(xp, carry)
    return out, carry



IV_CAP = 8
BLOCK_CAP = 4


def _max_masked_on_interval(a, b, clear_mask):
    """Exact maximum of (x & ~clear_mask) over all integers x in [a, b]."""
    if clear_mask == 0:
        return b
    best = b & ~clear_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~clear_mask
                if v > best:
                    best = v
    return best


def _check_multistep_r4b(p, t, j, const, cap_t):
    """True iff for every s in [const, cap_t) with carry c_{j-1} == 0, shifting y = s - const by +2^j
    preserves every downstream comparison [y_k >= C(p - k, t - k)] = 1 and every y_k mod 2^j until
    bit j is dropped (rem_w <= j or state t = 0 is reached)."""
    low = const & ((1 << j) - 1)
    if low == 0:
        return False
    s_min = (const & ~((1 << j) - 1)) + (1 << j)
    if s_min + (1 << j) < cap_t:
        return False
    lo = s_min - const
    hi = min(cap_t - 1, s_min + low - 1) - const
    if hi >= (1 << j):
        return False
    pp, tt = p - 1, t - 1
    while tt >= 1 and pp >= 0:
        c_next = comb(pp, tt)
        if lo < c_next or hi >= (1 << j):
            return False
        if tt == 1:
            return True
        rc_next = comb(pp, tt - 1)
        rw_next = max(1, (rc_next - 1).bit_length()) if rc_next > 1 else 0
        if rw_next <= j:
            return True
        lo -= c_next
        hi -= c_next
        pp -= 1
        tt -= 1
    return False


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None):
    """Uniform structural circuit for unrank_subset at every (m, D) (no size-capped pruning).

    Maintains physical state flags T ONLY for t in {1..D} (no dead tau_0 gate) together with a sound
    per-true-state interval over-approximation `bus_iv[t*]` (t* in {0..D}) and exact pending Rule-4b
    shift set `pending_shifts[t*]` (with at most one active shift per path: Rule 3 is gated on
    `not pending_shifts.get(t)`, while Rule 4b at `(p, t, j)` is eligible iff every pending shift
    `j1 in pending_shifts[t]` satisfies either `j1 >= rem_w and j < j1` or `j1 == j and carries[j][1] == 1`),
    satisfying the whole-range simulation invariant (I1)-(I3) of proof.md §4.3.
    """
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    def merge_iv_c(iv):
        if not iv:
            return []
        iv = sorted(iv)
        out = [list(iv[0])]
        for a, b in iv[1:]:
            if a <= out[-1][1] + 1:
                if b > out[-1][1]:
                    out[-1][1] = b
            else:
                out.append([a, b])
        res = [(a, b) for a, b in out]
        if len(res) > IV_CAP:
            _hit("iv_hull_collapse")
            return [(res[0][0], res[-1][1])]
        return res

    def mod_iv_c(iv, mod):
        out = []
        for a, b in iv:
            if b - a + 1 >= mod:
                return [(0, mod - 1)]
            ra, rb = a % mod, b % mod
            if ra <= rb:
                out.append((ra, rb))
            else:
                out.append((ra, mod - 1))
                out.append((0, rb))
        return merge_iv_c(out)

    def split_blocks_c(iv, width, fn):
        out = []
        step = 1 << width
        for a, b in iv:
            k, ke = a >> width, b >> width
            if ke - k > BLOCK_CAP:
                _hit("block_hull_collapse")
                out.append((k << width, ((ke + 1) << width) - 1))
                continue
            while k <= ke:
                off = k << width
                out.extend(fn(off, max(a - off, 0), min(b - off, step - 1)))
                k += 1
        return merge_iv_c(out)

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if wa == ZERO and wb == ZERO:
            return ONE_L if (table & 1) else ZERO_L
        if wa == ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
        if wb == ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa == wb:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa > wb:
            wa, wb = wb, wa
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO_L
        if table == 15:
            return ONE_L
        if table == 0b1100:
            return (wa, 0)
        if table == 0b0011:
            return (wa, 1)
        if table == 0b1010:
            return (wb, 0)
        if table == 0b0101:
            return (wb, 1)
        if allow_neg_out and (table & 1):
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)

    T = {D: ONE_L}
    bus_iv = {D: [(0, comb(m, D) - 1)]}
    r4b_msb_only = {}
    pending_shifts = {D: frozenset()}
    r5b_fired = False
    s = [(w, 0) for w in s_wires]
    member_lits = [ZERO_L] * m

    for p in range(m - 1, -1, -1):
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = ({t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
                  if w_s > 0 else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T})

        if _trace_out is not None:
            _trace_out.append((p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                               dict(r4b_msb_only), dict(pending_shifts), r5b_fired, w_s))

        incs, inc_unguarded, new_s_terms = {}, {}, []
        for t, Tt in T.items():
            if Tt == ZERO_L:
                continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero")
                incs[t] = Tt
                inc_unguarded[t] = False
                continue
            cap_t = comb(p + 1, t)
            if const >= cap_t:
                continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const

            only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t - 1, const))
            if only_msb_ge:
                _hit("rule3_only_msb_ge")
            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            for j in range(w_t):
                kb = (neg >> j) & 1
                carries.append((carry, kb))
                if only_msb_ge and j >= rem_w:
                    if j == w_t - 1:
                        carry = s[w_t - 1]
                    continue
                if not has_pend_t and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w:
                    hi_prefix = const & ~((1 << (j + 1)) - 1)
                    if (hi_prefix | (1 << j)) >= cap_t:
                        skipped_mask |= 1 << j
                        _hit("rule3_cap_prefix_skip")
                        continue
                _hit("carry_kb1" if kb else "carry_kb0")
                carry = lgate(0b1110, s[j], carry) if kb else lgate(0b1000, s[j], carry)

            can_omit = True
            mod_wt = 1 << w_t
            for t2, iv_raw in bus_iv.items():
                if t2 == t:
                    continue
                iv2 = mod_iv_c(iv_raw, mod_wt)
                if only_msb_ge:
                    if max((b_v for _, b_v in iv2), default=-1) < (1 << (w_t - 1)):
                        continue
                else:
                    if max((_max_masked_on_interval(a, b_v, skipped_mask) for a, b_v in iv2), default=-1) < const:
                        continue
                if t == 1 and t2 > 0:
                    const2 = comb(p, t2)
                    if const2 == 0 or (const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t):
                        _hit("rule5_t1_dom")
                        continue
                can_omit = False
                break
            _hit("rule5_unguarded" if can_omit else "rule5_guarded")
            inc = carry if can_omit else lgate(0b1000, Tt, carry)
            incs[t] = inc
            inc_unguarded[t] = can_omit
            if t == 1:
                _hit("rule1_skip_t1")
            else:
                _hit("rule2_trim_rem_w")
                new_s_terms.append((t, const, cap_t, inc, carries, w_t, rem_w))
        if not incs:
            continue
        inc_list = list(incs.values())
        inc_any = ZERO_L
        for idx_i, inc in enumerate(inc_list):
            inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=(idx_i < len(inc_list) - 1))
        member_lits[p] = inc_any

        r4_fold, r4b_applied = set(), {}
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            pend_cur = pending_shifts.get(t, frozenset())
            for j in range(min(w_t, rem_w)):
                if any(not ((j1 >= rem_w and j < j1) or (j1 == j and carries[j][1] == 1)) for j1 in pend_cur):
                    _hit("rule4b_pend_skip")
                    continue
                if carries[j][0] != ZERO_L and _check_multistep_r4b(p, t, j, const, cap_t):
                    r4_fold.add((t, j))
                    rc1 = comb(p - 1, t - 2)
                    rw1 = max(1, (rc1 - 1).bit_length()) if rc1 > 1 else 0
                    kb_j = carries[j][1]
                    _hit(f"rule4b_{'1step' if (t - 1 == 1 or rw1 <= j) else 'multistep'}_kb{kb_j}")
                    if j == rem_w - 1:
                        s_min = (const & ~((1 << j) - 1)) + (1 << j)
                        r4b_applied[t] = (j, s_min - const)

        newT, new_bus_iv, new_msb, new_pend = {}, {}, {}, {}
        if 0 in bus_iv or 1 in incs:
            iv0 = list(bus_iv.get(0, []))
            if 1 in incs and 1 in bus_iv:
                w_1 = max(1, (comb(p + 1, 1) - 1).bit_length()) if comb(p + 1, 1) > 1 else 0
                iv0.extend(split_blocks_c(
                    bus_iv[1], w_1,
                    lambda off, lo, hi, pv=p: [(off + pv, off + pv)] if lo <= pv <= hi else [],
                ))
            if iv0:
                new_bus_iv[0] = merge_iv_c(iv0)
                new_pend[0] = frozenset()

        for t in (set(T) | {t - 1 for t in incs}) - {0}:
            stay = T.get(t, ZERO_L)
            is_final_m0 = (p == 1 and t == 1)
            inc_above = incs.get(t + 1, ZERO_L)
            skip_or_above = False
            if t in incs:
                if t == 1 and 0 not in bus_iv and p <= 4:
                    stay = (incs[1][0], 1 - incs[1][1])
                    r5b_fired = True
                    _hit("rule5b_stay1")
                    if not inc_unguarded.get(1, False):
                        skip_or_above = True
                        _hit("rule5b_skip_or_above")
                else:
                    if is_final_m0 and r5b_fired:
                        skip_or_above = True
                        _hit("rule5b_final_p1")
                    stay = lgate(0b0100, stay, incs[t],
                                 allow_neg_out=not (is_final_m0 and (inc_above == ZERO_L or skip_or_above)))
            newT[t] = stay if skip_or_above else lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

            if newT[t] != ZERO_L:
                iv_list, pend_t = [], set()
                has_true_stay = (t in bus_iv and comb(p, t) > 0)
                if has_true_stay:
                    const_s, cap_s = comb(p, t), comb(p + 1, t)
                    w_s_t = max(1, (cap_s - 1).bit_length()) if cap_s > 1 else 0
                    iv_list.extend(split_blocks_c(
                        bus_iv[t], w_s_t,
                        lambda off, lo, hi, cs=const_s: [(off + lo, off + min(hi, cs - 1))] if lo <= cs - 1 else [],
                    ))
                has_true_above = ((t + 1) in bus_iv and (t + 1) in incs)
                if has_true_above:
                    const_ab, cap_ab, rem_ab = comb(p, t + 1), comb(p + 1, t + 1), comb(p, t)
                    rem_w_ab = max(1, (rem_ab - 1).bit_length()) if rem_ab > 1 else 0
                    w_ab = max(1, (cap_ab - 1).bit_length()) if cap_ab > 1 else 0
                    shifts_in = {j for tt, j in r4_fold if tt == t + 1 and j < rem_w_ab}
                    shifts_in |= {j for j in pending_shifts.get(t + 1, ()) if j < rem_w_ab}
                    pend_t |= shifts_in
                    hi_cap = ((1 << w_ab) - 1) if pending_shifts.get(t + 1) else (cap_ab - 1)
                    step_r = 1 << rem_w_ab

                    def _shift_blk(off_r, rlo, rhi, cab=const_ab, sr=step_r, sh=shifts_in):
                        ylo, yhi = (rlo - cab) & (sr - 1), (rhi - cab) & (sr - 1)
                        if (rhi - rlo) >= sr or ylo > yhi:
                            return [(off_r, off_r + sr - 1)]
                        res_r = [(off_r + ylo, off_r + yhi)]
                        for sj in sh:
                            res_r.append((off_r + min(sr - 1, ylo + (1 << sj)),
                                          off_r + min(sr - 1, yhi + (1 << sj))))
                        return res_r

                    def _sub_top(off, lo, hi, cab=const_ab, hcap=hi_cap, rw=rem_w_ab, sfn=_shift_blk):
                        slo, shi = max(lo, cab), min(hi, hcap)
                        if slo > shi:
                            return []
                        return [(off + a_r, off + b_r) for a_r, b_r in split_blocks_c([(slo, shi)], rw, sfn)]

                    iv_list.extend(split_blocks_c(bus_iv[t + 1], w_ab, _sub_top))
                new_bus_iv[t] = merge_iv_c(iv_list)
                new_pend[t] = frozenset(pend_t)
                if has_true_above and not has_true_stay and (t + 1) in r4b_applied and not pending_shifts.get(t + 1):
                    new_msb[t] = r4b_applied[t + 1]

        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, r4b_msb_only, pending_shifts = new_bus_iv, new_msb, new_pend
        if not T or p == 0:
            continue
        next_cap = max(comb(p, t) for t in T)
        next_w = max(1, (next_cap - 1).bit_length()) if next_cap > 1 else 0
        s = s[:next_w]
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            ns = list(s)
            for j in range(min(next_w, w_t, rem_w)):
                cy, kb = carries[j]
                if (t, j) in r4_fold:
                    if kb == 0:
                        ns[j] = lgate(0b0110, ns[j], inc)
                    continue
                _hit("rule4_normal_kb1" if kb else "rule4_normal_kb0")
                flip = lgate(0b0100 if kb else 0b1000, inc, cy)
                ns[j] = lgate(0b0110, ns[j], flip)
            s = ns
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]

def build_query(m, D):
    """The query circuit of proof.md §4.3: inputs the rank s (b = ceil(log2 C(m, D)) wires, least significant first)
    and the mask z (m wires); outputs v = 1_S (m wires) and q2 = z XOR v (m wires).
    Returns (circuit, s wires, z wires, v outputs, q2 outputs)."""
    c = Circuit()
    width = max(1, (comb(m, D) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z = [c.input() for _ in range(m)]
    v = build_unrank(c, s, m, D)
    q2 = [
        c.XNOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XOR(zj, vj)
        for zj, vj in zip(z, v)
    ]
    return c, s, z, v, q2


_Q = {}


def Q(m, D):
    """GQ: the number of gates of build_query(m, D) that feed an output (§4.3)."""
    if (m, D) not in _Q:
        c, _, _, v, q2 = build_query(m, D)
        _Q[(m, D)] = c.size(q2 + v)
    return _Q[(m, D)]


# ----------------------------------------------------------------------------- small-case test (rules §8.5)
def _slice(table, x, y, mask):
    """A two-input gate applied to bit-sliced values: bit j of each integer is the wire's value on input j."""
    out = 0
    if table & 1:
        out |= ~x & ~y
    if table & 2:
        out |= ~x & y
    if table & 4:
        out |= x & ~y
    if table & 8:
        out |= x & y
    return out & mask


def evaluate_sliced(c, columns, outputs):
    """Evaluate the built circuit on many inputs at once; columns[i] is the bit-sliced value of input wire i."""
    count = max(column.bit_length() for column in columns) if columns else 0
    mask = (1 << count) - 1 if count else 0
    val = {ZERO: 0, ONE: -1}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]] & mask, val[node[3]] & mask, mask)
        elif node[0] == "not":
            val[i] = ~val[node[1]] & mask
    return [val[o] & mask for o in outputs], mask


def colex_subsets(m, D):
    """All D-subsets of {0..m-1} in colex order, enumerated directly (not by the circuit's greedy rule)."""
    return sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))


# Exhaustive small cases (every rank s in [0, C(m, D)) AND every mask z in {0, 1}^m is evaluated):
# covers 100% of construction lines/branches of build_unrank used across all 31 listed points, including
# multi-step Rule 4b ((14, 7)) and interval/block hull collapses ((15, 3)).
SMALL_CASES = [(6, 3), (7, 3), (8, 3), (9, 3), (10, 3), (10, 5), (11, 3), (11, 5), (14, 7), (15, 3)]

# Supplementary high-degree / launch-scale functional checks (not claimed for §8.5 branch coverage).
REGIME_CASES = [(16, 5), (18, 9), (20, 7), (23, 5), (27, 11), (40, 17), (46, 13), (65, 29), (74, 25)]


def _rep_bits(val, width, times):
    """Tile a `width`-bit integer `val` `times` times by binary doubling."""
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1:
            res = (res << cur_w) | cur
        n >>= 1
        if n:
            cur = (cur << cur_w) | cur
            cur_w <<= 1
    return res


def check_unrank_invariant(m, D):
    """Mechanically verify the whole-range simulation invariant (I1)-(I3) of proof.md §4.3
    on EVERY valid rank s in [0, C(m, D)) and EVERY step p = m - 1 .. 0 of build_unrank(m, D)."""
    cap = comb(m, D)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    _ = build_unrank(c, s_wires, m, D, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk

    cur_t = [D] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, r5b_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            # (I1) State flags: exact one-hot for all t >= 2, and for t = 1 unless Rule 5b fired (m, D in {(6,3),(7,3)})
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                if tf >= 2 or not r5b_snap:
                    assert got == (1 if ts == tf else 0), ("I1", m, D, rk, p, tf, ts, got)
                else:
                    if ts == 1:
                        assert got == 1, ("I1-r5b-1", m, D, rk, p)
                    elif ts == 0:
                        assert got == 0, ("I1-r5b-0", m, D, rk, p)
                    elif rs < p:
                        assert got == 1, ("I1-r5b-hi", m, D, rk, p, ts, rs)
            # (I3) Physical bus value lies in sound true-state interval set bus_iv[ts]
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), (
                "I3", m, D, rk, p, ts, rs, s_bus, iv_snap.get(ts)
            )
            # (I2) Low w_{ts} bits equal exact residual rs or Rule-4b shifted rs + 2^j (with shift j in pend_snap[ts])
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0, ("I2-pow2", m, D, rk, p, ts, rs, s_lo)
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()), ("I2-pend", m, D, rk, p, ts, j_sh, pend_snap.get(ts))
                    assert rs >= comb(p, ts) and rs < diff, ("I2-contract", m, D, rk, p, ts, rs, s_lo)
                if ts in msb_snap and msb_snap[ts] == (w_ts - 1, comb(p, ts)):
                    assert ((s_lo >> (w_ts - 1)) & 1) == (1 if rs >= comb(p, ts) else 0), ("I2-msb", m, D, rk, p, ts)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    """Return a deterministic per-branch coverage report over the exhaustive `cases` alone vs `target_params`
    (defaulting to `PARAMS`): for each branch in `build_unrank`, records which exhaustive cases fire it,
    total firings in `cases`, and total firings in `target_params`. Asserts 0 uncovered branches."""
    if target_params is None:
        target_params = PARAMS
    per_branch_exh = {}
    per_branch_cases = {}
    for m, D in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_exh[name] = per_branch_exh.get(name, 0) + cnt
            per_branch_cases.setdefault(name, []).append(((m, D), cnt))
    per_branch_par = {}
    for m, D in target_params:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_par[name] = per_branch_par.get(name, 0) + cnt
    missing = sorted(set(per_branch_par) - set(per_branch_exh))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    rows = []
    for name in sorted(set(per_branch_exh) | set(per_branch_par)):
        rows.append({
            "branch": name,
            "exhaustive_firings": per_branch_exh.get(name, 0),
            "params_firings": per_branch_par.get(name, 0),
            "exhaustive_cases": per_branch_cases.get(name, []),
        })
    return rows


def small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    """Exhaustively verify every (m, D) in `cases`:
      1. Mechanically checks the simulation invariant (I1)-(I3) of proof.md §4.3 on every rank s < C(m, D)
         and every step p = m - 1 .. 0 (covering (6, 3, 3) within the exhaustive sweep).
      2. Builds the exact counted query circuit `build_query(m, D)` and evaluates it exhaustively on EVERY
         valid input — every rank s < C(m, D) and every mask z in {0, 1}^m — via chunked bit-slicing,
         comparing v and q2 against 1_S and z XOR 1_S for the s-th D-subset S in colex order (enumerated
         directly by sorting and checked against s = sum_t C(c_t, t)).
      3. When `cases` is the default `SMALL_CASES`, verifies `branch_coverage_report()` (0 rule-level
         tags in `PARAMS` missed by the exhaustive cases alone).

    The 10 default `SMALL_CASES` exhaustively cover 100% of rule-level tags, source lines, and Python
    bytecode instructions in `build_unrank`/`build_query` used across all listed points (no branch
    coverage is claimed from `REGIME_CASES`).
    When `cases` is the default `SMALL_CASES` (or `regime_cases` is supplied explicitly), also runs
    supplementary functional checks on `REGIME_CASES` (205 to 239 deduplicated deterministic (s, z)
    inputs per case, 143,832 output-wire checks total).
    Returns the total number of (input, output wire) pairs checked; raises AssertionError on any mismatch."""
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, PARAMS)
        if verbose:
            for r in cov_rows:
                first_cases = ", ".join(f"{p}:{n}" for p, n in r["exhaustive_cases"][:4])
                print(f"  {r['branch']:24s} exh={r['exhaustive_firings']:5d} params={r['params_firings']:6d} cases=[{first_cases}]")
    checked = 0
    for m, D in cases:
        check_unrank_invariant(m, D)
        subsets = colex_subsets(m, D)
        for s_value, S in enumerate(subsets):
            assert sum(comb(ct, t) for t, ct in enumerate(S, start=1)) == s_value
        c, s, z, v, q2 = build_query(m, D)
        assert c.size(q2 + v) == Q(m, D)
        block = 1 << m
        ones_blk = (1 << block) - 1
        z_cols = [int("".join("1" if (zv >> p) & 1 else "0" for zv in range(block - 1, -1, -1)), 2) for p in range(m)]
        z_flip = [ones_blk ^ zc for zc in z_cols]
        chunk = max(1, min(len(subsets), (1 << 18) // block))
        for off in range(0, len(subsets), chunk):
            end = min(len(subsets), off + chunk)
            cnt = end - off
            columns = []
            for bi in range(len(s)):
                col = 0
                for sv in range(end - 1, off - 1, -1):
                    col = (col << block) | (ones_blk if ((sv >> bi) & 1) else 0)
                columns.append(col)
            for p in range(m):
                columns.append(_rep_bits(z_cols[p], block, cnt))
            outs, _ = evaluate_sliced(c, columns, v + q2)
            for p in range(m):
                want_v, want_q2 = 0, 0
                for sv in range(end - 1, off - 1, -1):
                    in_s = (p in subsets[sv])
                    want_v = (want_v << block) | (ones_blk if in_s else 0)
                    want_q2 = (want_q2 << block) | (z_flip[p] if in_s else z_cols[p])
                assert outs[p] == want_v, ("v", m, D, p, off)
                assert outs[m + p] == want_q2, ("q2", m, D, p, off)
                checked += 2 * cnt * block

    if regime_cases is None:
        regime_cases = REGIME_CASES if cases is SMALL_CASES else ()
    for m, D in regime_cases:
        cap = comb(m, D)
        c, s_w, z_w, v_w, q2_w = build_query(m, D)
        assert c.size(q2_w + v_w) == Q(m, D)
        s_vals = list(range(min(32, cap))) + list(range(max(0, cap - 32), cap))
        for p_i in range(m - 1, -1, -1):
            for t_i in (1, D):
                if t_i <= p_i + 1 and D - t_i <= m - 1 - p_i:
                    pref = sum(comb(p_i + 1 + idx, t_i + idx + 1) for idx in range(D - t_i))
                    cv = comb(p_i, t_i)
                    for sv in (cv - 1, cv):
                        if 0 <= sv < comb(p_i + 1, t_i):
                            s_vals.append(pref + sv)
        h = 0x9E3779B97F4A7C15 ^ (m << 16) ^ D
        while len(s_vals) < 256:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            s_vals.append(h % cap)
        s_vals = sorted(set(s_vals))[:256]
        z_vals = []
        for _ in range(len(s_vals)):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_vals.append((h ^ (h >> 17)) & ((1 << m) - 1))
        cols = [int("".join("1" if (sv >> bi) & 1 else "0" for sv in reversed(s_vals)), 2) for bi in range(len(s_w))]
        cols += [int("".join("1" if (zv >> p_i) & 1 else "0" for zv in reversed(z_vals)), 2) for p_i in range(m)]
        outs, _ = evaluate_sliced(c, cols, v_w + q2_w)
        for idx_k, (sv, zv) in enumerate(zip(s_vals, z_vals)):
            S = [p_i for p_i in range(m) if (outs[p_i] >> idx_k) & 1]
            assert len(S) == D, ("weight", m, D, sv, S)
            assert sum(comb(ct, t_i) for t_i, ct in enumerate(S, start=1)) == sv, ("rank", m, D, sv, S)
            got_v = sum(1 << p_i for p_i in S)
            got_q2 = sum(((outs[m + p_i] >> idx_k) & 1) << p_i for p_i in range(m))
            assert got_q2 == (zv ^ got_v), ("q2", m, D, sv, zv)
            checked += 2 * m
    return checked

# ----------------------------------------------------------------------------- the cost theorem (§5)
def point(m, D, w=W):
    if D % 2 == 0 or D < 3 or 2 * D > m:
        raise ValueError("needs odd D with 3 <= D <= m/2")
    r = (D - 1) // 2
    v = V(m, r)
    server = dict(S=w * 2 ** m, R=v, B=v, U=w * v, GA=m, GP=w * Z(m, D), Cq=m, Ca=w * v)
    GR = sum(comb(m, s) for s in range(2, r + 1)) + w * (4 * v - 3) + 3 * (w - 1)
    return dict(family="finite-differences", variant="fd-table-4KiB", params=dict(m=m, D=D, k=w),
                source_stated=True, n0=w * comb(m, D), servers=[dict(server), dict(server)],
                GQ=Q(m, D), GR=GR, kc="perfect", kp="perfect")


# The challenge starter's 31 listed instances (Part II section 6).  In this submission they serve only as the
# coverage target of the starter's query-circuit tests (branch_coverage_report); they are NOT native points of this
# submission, whose native points are native_points() below (Part III / Part IV).
PARAMS = [(16, 5), (20, 7), (23, 5), (23, 9), (27, 11), (29, 5), (29, 7), (32, 13), (33, 9), (35, 15), (36, 9),
          (36, 15), (40, 17), (41, 11), (41, 17), (43, 13), (45, 19), (46, 13), (51, 15), (52, 23), (53, 17),
          (53, 23), (56, 17), (56, 25), (60, 19), (61, 27), (64, 21), (65, 29), (66, 21), (70, 23), (74, 25)]
assert len(PARAMS) == 31


def starter_native_points(grid_sizes=None, cap=None, w=W):
    """The starter's 31 points (Part II section 6), for reference only; not listed by this submission."""
    return [point(m, D, w) for m, D in PARAMS]


def ceil_div(a, b):
    return -(-a // b)


def index_width(n):
    """ell = ceil(log2 n) wires for the index (rules section 3); n >= 2 here."""
    return (n - 1).bit_length()


# ============================================================================== Part I: split download selector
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


def split_small_case_test():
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




# ============================================================================== Part I native points: split download
def split_point(N):
    """SPLIT(N, best_l(N)) of proof.md Part I."""
    h1, h2 = ceil_div(N, 2), N // 2
    l = best_l(N)
    servers = []
    for h in (h1, h2):
        R = ceil_div(h, W)
        servers.append(dict(S=h, R=R, B=R, U=h, GA=0, GP=0, Cq=0, Ca=h))
    return dict(family="split-download", params=dict(N=N, l=l), n0=N, servers=servers,
                GQ=0, GR=sel_count(N, l), kc="perfect", kp="perfect")



# ============================================================================== shared gate-level helpers
class LC:
    """Literal layer over Circuit: a literal is (node, neg).  Negations (including inputs that are NOT nodes of
    the starter's query circuit) are absorbed into gate tables, constants and one-input functions are folded
    here, so this layer never builds a NOT gate."""

    def __init__(self, c):
        self.c = c

    def norm(self, l):
        a, na = l
        if a == ONE:
            return (ZERO, na ^ 1)
        while a >= 0 and self.c.nodes[a][0] == "not":
            a, na = self.c.nodes[a][1], na ^ 1
            if a == ONE:
                return (ZERO, na ^ 1)
        return (a, na)

    def g(self, table, la, lb):
        (a, na), (b, nb) = self.norm(la), self.norm(lb)
        f = lambda x, y: (table >> (2 * (x ^ na) + (y ^ nb))) & 1
        if a == ZERO and b == ZERO:
            return (ZERO, f(0, 0))
        if a == ZERO or b == ZERO or a == b:
            if a == ZERO:
                g0, g1, wv = f(0, 0), f(0, 1), b
            elif b == ZERO:
                g0, g1, wv = f(0, 0), f(1, 0), a
            else:
                g0, g1, wv = f(0, 0), f(1, 1), a
            if g0 == g1:
                return (ZERO, g0)
            return (wv, 0 if (g0, g1) == (0, 1) else 1)
        t = 0
        for x in (0, 1):
            for y in (0, 1):
                if f(x, y):
                    t |= 1 << (2 * x + y)
        if t in (0, 15):
            return (ZERO, 1 if t == 15 else 0)
        if t in (0b1100, 0b0011):
            return (a, 0 if t == 0b1100 else 1)
        if t in (0b1010, 0b0101):
            return (b, 0 if t == 0b1010 else 1)
        out = self.c.gate(t, a, b)
        assert out >= 0 and self.c.nodes[out][0] == "g"
        return (out, 0)

    def AND(self, a, b): return self.g(0b1000, a, b)
    def OR(self, a, b): return self.g(0b1110, a, b)
    def XOR(self, a, b): return self.g(0b0110, a, b)

    def MUX(self, s, a, b):
        return self.XOR(a, self.AND(s, self.XOR(a, b)))


def neg(l):
    return (l[0], l[1] ^ 1)


def fd_sets(m, r):
    """The listed sets E (|E| <= r) in the starter's public order: by size, then lexicographically."""
    return [E for e in range(r + 1) for E in combinations(range(m), e)]


def fdz_eval(P, i, dbs, zs=None):
    """Bit-sliced evaluation: lane = db * 2^m + z.  Returns (values dict, mask, lanes)."""
    c = P["c"]
    m = len(P["z"])
    nz = 1 << m
    lanes = len(dbs) * nz
    mask = (1 << lanes) - 1
    val = {ZERO: 0, ONE: mask}
    for bit, u in enumerate(P["idx"]):
        val[u] = mask if (i >> bit) & 1 else 0
    for bit, u in enumerate(P["z"]):
        step = 1 << bit
        unit = ((1 << step) - 1) << step
        pat, plen = unit, step << 1
        while plen < lanes:
            pat |= pat << plen
            plen <<= 1
        val[u] = pat & mask
    zblock = (1 << nz) - 1
    for t, u in enumerate(P["x"]):
        col = 0
        for L, d in enumerate(dbs):
            if (d >> t) & 1:
                col |= zblock << (L * nz)
        val[u] = col
    for u, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[u] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[u] = ~val[nd[1]] & mask
    return val, mask


def lv(val, l, mask):
    return (val[l[0]] ^ (mask if l[1] else 0)) & mask


def odc_scan_nodes(c, outs, cols, mask, exempt, only=None):
    """Exact single-gate output-level scan on Circuit nodes (gates and NOT gates; exempt nodes skipped): every
    counted node replaced by {0, 1, a, NOT a, b, NOT b} and compared on ALL outputs over all lanes (fan-out cone
    re-evaluated).  Returns removable nodes."""
    import heapq
    ref = {ZERO: 0, ONE: mask}
    ref.update(cols)
    cons = {}
    for u, nd in enumerate(c.nodes):
        if nd[0] == "g":
            ref[u] = _slice(nd[1], ref[nd[2]], ref[nd[3]], mask)
            deps = {nd[2], nd[3]}
        elif nd[0] == "not":
            ref[u] = ~ref[nd[1]] & mask
            deps = {nd[1]}
        else:
            continue
        for d in deps:
            if d >= 0:
                cons.setdefault(d, []).append(u)
    out_nodes = set(outs)
    reach = set()
    st = [o for o in outs if o >= 0]
    while st:
        u = st.pop()
        if u in reach:
            continue
        reach.add(u)
        nd = c.nodes[u]
        if nd[0] == "g":
            st += [d for d in nd[2:4] if d >= 0]
        elif nd[0] == "not" and nd[1] >= 0:
            st.append(nd[1])
    bad = []
    for g in sorted(reach):
        nd = c.nodes[g]
        if nd[0] not in ("g", "not") or g in exempt or (only is not None and g not in only):
            continue
        if nd[0] == "not" and all(u in exempt for u in cons.get(g, [])):
            continue                                  # a NOT gate feeding only read addresses (rules section 5)
        ins = [nd[2], nd[3]] if nd[0] == "g" else [nd[1]]
        reps = [0, mask]
        for a in ins:
            reps += [ref[a], ~ref[a] & mask]
        for rep in reps:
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
                n2 = c.nodes[u]
                get = lambda t: changed.get(t, ref[t])
                nv = _slice(n2[1], get(n2[2]), get(n2[3]), mask) if n2[0] == "g" else ~get(n2[1]) & mask
                if nv != ref[u]:
                    changed[u] = nv
                    for w_ in cons.get(u, []):
                        heapq.heappush(heap, w_)
            if not (out_nodes & changed.keys()):
                bad.append(g)
                break
    return bad


def odc_scan_pairs(c, outs, cols, mask, exempt, pairs=None):
    """Like odc_scan_nodes, per replacement: returns the set of (gate, kind) with no witness on these lanes, kind in
    0..5 = {0, 1, a, NOT a, b, NOT b} (kinds 2..3 = first input, 4..5 = second; NOT gates have kinds 0..3).
    `pairs` restricts the scan to the given pairs.  A pair absent from the result has a witness lane: replacing that
    gate by that wire changes some output on a valid execution.  Batches of lanes are combined by intersecting
    their results (a gate is non-removable once every one of its replacements has a witness in some batch)."""
    import heapq
    ref = {ZERO: 0, ONE: mask}
    ref.update(cols)
    cons = {}
    for u, nd in enumerate(c.nodes):
        if nd[0] == "g":
            ref[u] = _slice(nd[1], ref[nd[2]], ref[nd[3]], mask)
            deps = {nd[2], nd[3]}
        elif nd[0] == "not":
            ref[u] = ~ref[nd[1]] & mask
            deps = {nd[1]}
        else:
            continue
        for d in deps:
            if d >= 0:
                cons.setdefault(d, []).append(u)
    out_nodes = set(outs)
    reach = set()
    st = [o for o in outs if o >= 0]
    while st:
        u = st.pop()
        if u in reach:
            continue
        reach.add(u)
        nd = c.nodes[u]
        if nd[0] == "g":
            st += [d for d in nd[2:4] if d >= 0]
        elif nd[0] == "not" and nd[1] >= 0:
            st.append(nd[1])
    nowit = set()
    for g in sorted(reach):
        nd = c.nodes[g]
        if nd[0] not in ("g", "not") or g in exempt:
            continue
        if nd[0] == "not" and all(u in exempt for u in cons.get(g, [])):
            continue
        ins = [nd[2], nd[3]] if nd[0] == "g" else [nd[1]]
        reps = [0, mask]
        for a in ins:
            reps += [ref[a], ~ref[a] & mask]
        for kind, rep in enumerate(reps):
            if pairs is not None and (g, kind) not in pairs:
                continue
            if rep == ref[g]:
                nowit.add((g, kind))
                continue
            changed = {g: rep}
            heap = list(cons.get(g, []))
            heapq.heapify(heap)
            done = set()
            while heap:
                u = heapq.heappop(heap)
                if u in done:
                    continue
                done.add(u)
                n2 = c.nodes[u]
                get = lambda t: changed.get(t, ref[t])
                nv = _slice(n2[1], get(n2[2]), get(n2[3]), mask) if n2[0] == "g" else ~get(n2[1]) & mask
                if nv != ref[u]:
                    changed[u] = nv
                    for w_ in cons.get(u, []):
                        heapq.heappush(heap, w_)
            if not (out_nodes & changed.keys()):
                nowit.add((g, kind))
    return nowit


def joint_odc(P, extra_exempt=()):
    """Exact ODC scan of a joint protocol circuit P over every index, every coin vector, the zero database and every
    unit vector (lane = (i, db, z)).  For fixed (i, z) every output is affine in x before and after any single-gate
    replacement, so these databases expose every output change: the scan is exact."""
    c, n0 = P["c"], P["n0"]
    m = len(P["z"])
    dbs = [0] + [1 << t for t in range(n0)]
    nz = 1 << m
    per = len(dbs) * nz
    lanes = n0 * per
    mask = (1 << lanes) - 1

    def periodic(unit, period):
        pat, plen = unit, period
        while plen < lanes:
            pat |= pat << plen
            plen <<= 1
        return pat & mask

    cols = {}
    for bit, u in enumerate(P["z"]):
        step = 1 << bit
        cols[u] = periodic(((1 << step) - 1) << step, step << 1)
    zblock = (1 << nz) - 1
    for t, u in enumerate(P["x"]):
        unit = 0
        for L, d in enumerate(dbs):
            if (d >> t) & 1:
                unit |= zblock << (L * nz)
        cols[u] = periodic(unit, per)
    iblock = (1 << per) - 1
    for bit, u in enumerate(P["idx"]):
        col = 0
        for i in range(n0):
            if (i >> bit) & 1:
                col |= iblock << (i * per)
        cols[u] = col
    outs = list(P["q2"]) + [u for a in P["answers"] for u in a] + [P["out"][0]]
    assert P["out"][1] == 0, "output literal must be positive"
    return odc_scan_nodes(c, outs, cols, mask, set(P["exempt"]) | set(extra_exempt))



import hashlib


def _h(x, mask):
    return hashlib.blake2b(x.to_bytes((mask.bit_length() + 7) // 8, 'little'), digest_size=16).digest()


def dup_classes(c, cols, mask, nodes):
    """Group `nodes` (gates and wires) by their value column up to complement; returns groups of size >= 2."""
    val = {ZERO: 0, ONE: mask}
    val.update(cols)
    for u, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[u] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[u] = ~val[nd[1]] & mask
    groups = {}
    for u in nodes:
        x = val[u]
        key = x if not (x & 1) else (~x & mask)
        groups.setdefault(key, []).append(u)
    return [g for k, g in groups.items() if len(g) >= 2 or k == 0]


def pred_lane_cols(D, v, z, q2, batch):
    """Lanes (S, z) for S in batch (D-subsets) and every z."""
    m = 2 * D - 1
    nz = 1 << m
    zblk = (1 << nz) - 1
    cols = {}
    for p in range(m):
        step = 1 << p
        unit = ((1 << step) - 1) << step
        pat, pl = unit, step << 1
        while pl < nz:
            pat |= pat << pl
            pl <<= 1
        zc = 0
        vc = 0
        for bi, S in enumerate(batch):
            zc |= pat << (bi * nz)
            if p in S:
                vc |= zblk << (bi * nz)
        cols[z[p][0]] = zc
        cols[v[p][0]] = vc
        cols[q2[p][0]] = zc ^ vc
    return cols, (1 << (len(batch) * nz)) - 1


def pred_dups(D, batches):
    """Functional duplicates (equal or complementary on every lane (S, z), S in the batches) among the predicate
    circuit's gates and its input wires.  A pair is reported only if it agrees on every batch."""
    m = 2 * D - 1
    c = Circuit()
    lc = LC(c)
    v = [(c.input(), 0) for _ in range(m)]
    z = [(c.input(), 0) for _ in range(m)]
    q2 = [(c.input(), 0) for _ in range(m)]
    rho = build_fdh_predicates(lc, D, v, z, q2)
    outs = [l[0] for j in range(2) for l in rho[j].values()]
    reach = set()
    st = list(outs)
    while st:
        u = st.pop()
        if u in reach or u < 0:
            continue
        reach.add(u)
        if c.nodes[u][0] == "g":
            st += [c.nodes[u][2], c.nodes[u][3]]
    nodes = sorted(reach)
    sig = {u: [] for u in nodes}
    pol0 = {}
    for batch in batches:
        cols, mask = pred_lane_cols(D, v, z, q2, batch)
        val = {ZERO: 0, ONE: mask}
        val.update(cols)
        for u, nd in enumerate(c.nodes):
            if nd[0] == "g":
                val[u] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        for u in nodes:
            x = val[u]
            p = x & 1
            pol0.setdefault(u, p)
            nx = x ^ (mask if p else 0)
            sig[u].append((_h(nx, mask) if nx else 0, p ^ pol0[u]))
    groups = {}
    for u in nodes:
        groups.setdefault(tuple(sig[u]), []).append(u)
    # a group of size >= 2 = functional duplicates (up to complement); a key of all-zero columns = a constant node
    return [g for k, g in groups.items() if len(g) >= 2 or all(col == 0 and rel == 0 for col, rel in k)], c

# ============================================================================== Part III: FDH, half-cube finite
# differences (proof.md Part III).  m = 2D - 1: exactly one of y, NOT y has weight >= D, so the heavy points are
# stored in 2^(m-1) blocks at address alpha(y) = y[0..m-2] XOR (NOT y_{m-1})^(m-1).
def fdh_dims(D):
    assert D % 2 == 1 and D >= 3
    m = 2 * D - 1
    r = (D - 1) // 2
    C = comb(m, D)
    rw = max(1, (C - 1).bit_length())
    return m, r, C, rw


def alpha(y, m):
    """Block address of point y (an integer, bit p = y_p): the low m-1 bits of y if y_{m-1} = 1, else of NOT y."""
    low = y & ((1 << (m - 1)) - 1)
    return low if (y >> (m - 1)) & 1 else low ^ ((1 << (m - 1)) - 1)


def build_counters(lc, x, lo, hi, memo=None):
    """U_t = [weight(x) >= t] for t in [lo, hi] by the counter recursion
    U(p, k) = U(p-1, k) OR (U(p-1, k-1) AND x_{p-1}); folded at k <= 0 (1) and k > p (0).
    `memo` receives every built U(p, k) = [at least k ones among x_0..x_{p-1}]."""
    if memo is None:
        memo = {}

    def at_least(p, k):
        if k <= 0:
            return (ZERO, 1)
        if k > p:
            return (ZERO, 0)
        if (p, k) not in memo:
            memo[(p, k)] = lc.OR(at_least(p - 1, k), lc.AND(at_least(p - 1, k - 1), x[p - 1]))
        return memo[(p, k)]

    return {t: at_least(len(x), t) for t in range(lo, hi + 1)}


def build_fdh_predicates(lc, D, v, z, q2):
    """rho[j][E] for server j in {0, 1} and each listed E (Part III section 4.4).
    L[E, k] = [|z & E| <= k] (shared by both servers; for a prefix set E = {0..e-1}, e >= 2, it is the existing
    counter wire NOT U(e, k+1) of the z counter network);
    T1[E] = [|z ^ 1_E| >= D] = U_{D+e}(z) OR OR_{k<e} (L[E,k] AND U_{D-e+2k}(z))  (exact);
    T2[E] = U_{D+e}(q2) OR OR_{k=1..e} (NOT L[E,k-1] AND U_{D+e-2k}(q2))         (= [|q2 ^ 1_E| >= D] when E <= v);
    rho[j][()] = T_j[()], rho[j][E] = pi_E AND T_j[E]."""
    m, r, C, rw = fdh_dims(D)
    sets = fd_sets(m, r)
    Uzm = {}
    Uz = build_counters(lc, z, D - r, D + r, Uzm)
    Uq = build_counters(lc, q2, D - r, D + r)
    ONE_L, ZERO_L = (ZERO, 1), (ZERO, 0)
    L = {}

    def Lg(E, k):
        if k >= len(E):
            return ONE_L
        if k < 0:
            return ZERO_L
        return L[(E, k)]

    for E in sets:
        if not E:
            continue
        p, Ep = E[-1], E[:-1]
        for k in range(len(E)):
            if len(E) >= 2 and E == tuple(range(len(E))):
                # prefix set {0..e-1}: [|z & E| <= k] = NOT U(e, k+1), an existing counter wire (no new gate)
                L[(E, k)] = neg(Uzm[(len(E), k + 1)])
            else:
                L[(E, k)] = lc.AND(Lg(Ep, k), lc.OR(neg(z[p]), Lg(Ep, k - 1)))
    pi = {(): ONE_L}
    for E in sets:
        if len(E) == 1:
            pi[E] = v[E[0]]
        elif len(E) >= 2:
            pi[E] = lc.AND(pi[E[:-1]], v[E[-1]])
    rho = [{}, {}]
    for E in sets:
        e = len(E)
        t1 = Uz[D + e]
        for k in range(e):
            t1 = lc.OR(t1, lc.AND(Lg(E, k), Uz[D - e + 2 * k]))
        t2 = Uq[D + e]
        for k in range(1, e + 1):
            t2 = lc.OR(t2, lc.AND(neg(Lg(E, k - 1)), Uq[D + e - 2 * k]))
        rho[0][E] = t1 if e == 0 else lc.AND(pi[E], t1)
        rho[1][E] = t2 if e == 0 else lc.AND(pi[E], t2)
    return rho


_CNTU = {}


def counter_count(D):
    """Gates of one counter network build_counters(x, D - r, D + r) on m = 2D - 1 inputs (procedure-defined)."""
    if D not in _CNTU:
        m, r, C, rw = fdh_dims(D)
        c = Circuit()
        lc = LC(c)
        x = [(c.input(), 0) for _ in range(m)]
        U = build_counters(lc, x, D - r, D + r)
        outs = [l[0] for l in U.values()]
        assert all(o >= 0 and l[1] == 0 for o, l in zip(outs, U.values()))
        _CNTU[D] = c.size(outs)
    return _CNTU[D]


def fdh_gpred(D):
    """G_pred(D) = 2 cntU(D) + sum_{e=2..r} (C(m,e) - 1) 2(e-1) [L; prefix sets reuse counter wires]
    + 2 sum_{e=1..r} C(m,e) 2e [T1, T2] + sum_{e=2..r} C(m,e) [pi] + 2 (V(m,r) - 1) [rho]."""
    m, r, C, rw = fdh_dims(D)
    return (2 * counter_count(D)
            + sum((comb(m, e) - 1) * 2 * (e - 1) for e in range(2, r + 1))
            + 2 * sum(comb(m, e) * 2 * e for e in range(1, r + 1))
            + sum(comb(m, e) for e in range(2, r + 1))
            + 2 * (V(m, r) - 1))


def fdh_gpred_built(D):
    """The same count by building the predicate circuit (small D only)."""
    m, r, C, rw = fdh_dims(D)
    c = Circuit()
    lc = LC(c)
    v = [(c.input(), 0) for _ in range(m)]
    z = [(c.input(), 0) for _ in range(m)]
    q2 = [(c.input(), 0) for _ in range(m)]
    rho = build_fdh_predicates(lc, D, v, z, q2)
    outs = [l[0] for j in range(2) for l in rho[j].values()]
    assert all(o >= 0 for o in outs), "no predicate is constant"
    assert not any(nd[0] == "not" for nd in c.nodes), "no NOT gate"
    return c.size(outs)


def fdh_counts(D, w=W):
    """Closed forms of Part III section 0."""
    m, r, C, rw = fdh_dims(D)
    Vr = V(m, r)
    GR = fdh_gpred(D) + w * (4 * Vr - 1) + 3 * (w - 1)
    return dict(n0=w * C, S=w * (1 << (m - 1)), R=Vr, B=Vr, U=w * Vr, GA=2 * (m - 1), GP=w * Z(m, D),
                Cq=m, Ca=w * Vr, GQ=Q(m, D), GR=GR)


def fdh_point(D, w=W):
    k = fdh_counts(D, w)
    srv = {key: k[key] for key in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")}
    m = 2 * D - 1
    return dict(family="fd-half-cube", params=dict(m=m, D=D), n0=k["n0"], servers=[dict(srv), dict(srv)],
                GQ=k["GQ"], GR=k["GR"], kc="perfect", kp="perfect")


# ------------------------------------------------------------------------- gate-level protocol (small cases)
def fdh_answer_addresses(c, q, m, sets):
    """The answer circuit's address logic: t_i = XNOR(q_i, q_{m-1}) (i < m-1) and NOT t_i; the address of read E
    is (t_i XOR [i in E] XOR [m-1 in E])_i, i.e. alpha(q XOR 1_E).  Returns (addresses, counted gate nodes)."""
    t = [c.XNOR(q[i], q[m - 1]) for i in range(m - 1)]
    nt = [c.NOT(ti) for ti in t]
    addrs = []
    for E in sets:
        top = (m - 1) in E
        addrs.append([nt[i] if ((i in E) != top) else t[i] for i in range(m - 1)])
    return addrs, t + nt


def zeta_heavy(c, xs, m, D, wp):
    """The starter's zeta transform (light points stay constant zero).  Returns {y: [wp node]} for heavy y."""
    Ts = colex_subsets(m, D)
    out = {}
    for cc in range(wp):
        Fy = [ZERO] * (1 << m)
        for rank, T in enumerate(Ts):
            Fy[sum(1 << p for p in T)] = xs[wp * rank + cc]
        for p in range(m):
            for y in range(1 << m):
                if (y >> p) & 1:
                    Fy[y] = c.XOR(Fy[y], Fy[y ^ (1 << p)])
        for y in range(1 << m):
            if bin(y).count("1") < D:
                assert Fy[y] == ZERO, "light points stay constant zero"
            else:
                out.setdefault(y, []).append(Fy[y])
    return out


def fdh_accumulate(lc, blocks, preds):
    """Per bit: XOR over all blocks of (pred AND bit).  Gates w (2 N - 1) for N blocks with non-constant preds."""
    a = None
    for blk, pr in zip(blocks, preds):
        masked = [lc.AND(pr, (b, 0) if isinstance(b, int) else b) for b in blk]
        a = masked if a is None else [lc.XOR(x, y) for x, y in zip(a, masked)]
    return a


def build_fdh_protocol(D, wp):
    """The whole FDH protocol as one circuit at record width wp (a power of two; wp = w in the theorem).  Read
    nodes are expanded into multiplexers whose gates are returned as `exempt`, appended without merging."""
    m, r, C, rw = fdh_dims(D)
    cb = wp.bit_length() - 1
    assert wp == 1 << cb
    c = Circuit()
    lc = LC(c)
    exempt = set()
    idx = [c.input() for _ in range(cb + rw)]
    z = [c.input() for _ in range(m)]
    n0 = wp * C
    x = [c.input() for _ in range(n0)]
    s_wires = idx[cb:]
    v = build_unrank(c, s_wires, m, D)
    q2 = [c.XNOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XOR(zj, vj)
          for zj, vj in zip(z, v)]
    q1 = list(z)
    heavy = zeta_heavy(c, x, m, D, wp)
    DS = {alpha(y, m): heavy[y] for y in heavy}
    assert sorted(DS) == list(range(1 << (m - 1)))
    sets = fd_sets(m, r)

    def raw_lit(table, la, lb):
        (a, na), (b, nb) = la, lb
        t = 0
        for xx in (0, 1):
            for yy in (0, 1):
                if (table >> (2 * (xx ^ na) + (yy ^ nb))) & 1:
                    t |= 1 << (2 * xx + yy)
        c.nodes.append(("g", t, a, b))
        u = len(c.nodes) - 1
        exempt.add(u)
        return u

    def dec(bits):                                     # exempt one-hot of an address
        if len(bits) == 1:
            return [(bits[0], 1), (bits[0], 0)]
        h = len(bits) // 2
        lo, hi = dec(bits[:h]), dec(bits[h:])
        return [(raw_lit(0b1000, hi[y >> h], lo[y & ((1 << h) - 1)]), 0) for y in range(1 << len(bits))]

    answers = []
    for q in (q1, q2):
        addrs, _ = fdh_answer_addresses(c, q, m, sets)
        ans = []
        for addr in addrs:
            sel = dec(addr)
            for cc in range(wp):
                terms = [(raw_lit(0b1000, sel[a], (DS[a][cc], 0)), 0) for a in range(1 << (m - 1))
                         if DS[a][cc] != ZERO]
                acc = terms[0]
                for tt in terms[1:]:
                    acc = (raw_lit(0b1110, acc, tt), 0)
                ans.append(acc[0])
        answers.append(ans)
    rho = build_fdh_predicates(lc, D, [(u, 0) for u in v], [(u, 0) for u in z], [(u, 0) for u in q2])
    blocks, preds = [], []
    for j in range(2):
        for t, E in enumerate(sets):
            blocks.append(answers[j][t * wp:(t + 1) * wp])
            preds.append(rho[j][E])
    cur = fdh_accumulate(lc, blocks, preds)
    for bit in range(cb):
        sl = (idx[bit], 0)
        cur = [lc.MUX(sl, cur[2 * t], cur[2 * t + 1]) for t in range(len(cur) // 2)]
    return dict(c=c, idx=idx, z=z, x=x, q2=q2, v=v, answers=answers, out=cur[0], exempt=exempt, n0=n0, wp=wp)


def fdh_protocol_test(D, wp, rng, n_random=8):
    P = build_fdh_protocol(D, wp)
    n0 = P["n0"]
    dbs = [0] + [1 << t for t in range(n0)] + [rng.getrandbits(n0) for _ in range(n_random)]
    checks = 0
    for i in range(n0):
        val, mask = fdz_eval(P, i, dbs)
        assert lv(val, P["out"], mask) == val[P["x"][i]], ("FDH wrong output", D, wp, i)
        checks += mask.bit_length()
    return checks


def fdh_odc(D, wp):
    """Exact ODC scan of the joint FDH protocol circuit (every index, every coin vector, zero + unit databases)."""
    P = build_fdh_protocol(D, wp)
    return joint_odc(P), P


def fdh_count_check(D, wp, prep=True):
    """Gate counts of the separately built circuits vs the closed forms (record width wp)."""
    m, r, C, rw = fdh_dims(D)
    k = fdh_counts(D, wp)
    assert fdh_gpred_built(D) == fdh_gpred(D), D
    c = Circuit()
    lc = LC(c)
    cb = wp.bit_length() - 1
    cbits = [(c.input(), 0) for _ in range(cb)]
    v = [(c.input(), 0) for _ in range(m)]
    z = [(c.input(), 0) for _ in range(m)]
    q2 = [(c.input(), 0) for _ in range(m)]
    sets = fd_sets(m, r)
    blocks = [[(c.input(), 0) for _ in range(wp)] for _ in range(2 * len(sets))]
    rho = build_fdh_predicates(lc, D, v, z, q2)
    cur = fdh_accumulate(lc, blocks, [rho[j][E] for j in range(2) for E in sets])
    for bit in range(cb):
        cur = [lc.MUX(cbits[bit], cur[2 * t], cur[2 * t + 1]) for t in range(len(cur) // 2)]
    assert cur[0][1] == 0
    gr = c.size([cur[0][0]])
    assert not any(nd[0] == "not" for nd in c.nodes)
    assert gr == k["GR"], (D, wp, gr, k["GR"])
    ca = Circuit()
    q = [ca.input() for _ in range(m)]
    addrs, gates = fdh_answer_addresses(ca, q, m, sets)
    assert ca.size([b for a in addrs for b in a]) == k["GA"] == len(set(gates))
    for qv in range(1 << m) if m <= 9 else []:
        vals = ca.evaluate([(qv >> p) & 1 for p in range(m)], [b for a in addrs for b in a])
        for t_, E in enumerate(sets):
            got = sum(vals[t_ * (m - 1) + i] << i for i in range(m - 1))
            assert got == alpha(qv ^ sum(1 << p for p in E), m)
    if prep:
        c2 = Circuit()
        xs = [c2.input() for _ in range(wp * C)]
        heavy = zeta_heavy(c2, xs, m, D, wp)
        assert len(heavy) == 1 << (m - 1)
        assert c2.size([u for y in heavy for u in heavy[y]]) == k["GP"], (D, wp)
    return gr

def fdh_query_scan(D):
    """Exact ODC scan of the starter's query circuit build_query(m, D) on EVERY rank, with z = 0 and z = all ones
    (outputs v and q2).  Every gate of the unrank part depends on the rank only, and each q2 gate is z_p XOR v_p,
    so these lanes expose every replacement that changes an output.  Returns removable nodes."""
    m, r, C, rw = fdh_dims(D)
    c, s, z, v, q2 = build_query(m, D)
    mask = (1 << (2 * C)) - 1                         # lanes (rank, z) for z = 0 and z = all ones
    lo = sum(1 << rk for rk in range(C))
    cols = {u: sum(1 << rk for rk in range(C) if (rk >> bi) & 1) * ((1 << C) + 1) for bi, u in enumerate(s)}
    for u in z:
        cols[u] = lo << C
    return odc_scan_nodes(c, list(v) + list(q2), cols, mask, set())


def fdh_prep_scan(D, wp):
    """Exact ODC scan of the preprocessing circuit with the stored (heavy) bits as outputs, over the zero database
    and every unit vector (the circuit is linear in x, so this is exact)."""
    m, r, C, rw = fdh_dims(D)
    c = Circuit()
    xs = [c.input() for _ in range(wp * C)]
    heavy = zeta_heavy(c, xs, m, D, wp)
    n = len(xs)
    mask = (1 << (n + 1)) - 1
    cols = {u: 1 << (t + 1) for t, u in enumerate(xs)}
    return odc_scan_nodes(c, [u for y in heavy for u in heavy[y]], cols, mask, set())


def fdh_lane_test(D, wp, lanes_spec, rng, scan=True, only=None, ref_prep=False):
    """Gate-level simulation of the whole protocol on the given lanes (index, coin vector, database), using the
    separately built circuits: query, preprocessing, answer addresses (reads performed by table lookup at the
    computed address), reconstruction.  Checks out = x_i on every lane; then (scan=True) an ODC scan of the
    reconstruction circuit on these lanes: a gate is reported non-removable only with a witness lane, so an empty
    result proves that no reconstruction gate is removable."""
    m, r, C, rw = fdh_dims(D)
    sets = fd_sets(m, r)
    cb = wp.bit_length() - 1
    n0 = wp * C
    # query circuit
    qc, s_w, z_w, v_w, q2_w = build_query(m, D)
    # preprocessing circuit, evaluated on every database of the lanes
    dbs = sorted({d for (_, _, d) in lanes_spec})
    nd = len(dbs)
    if ref_prep:                                       # reference zeta transform in Python (same values)
        colx = [sum(1 << L for L, d in enumerate(dbs) if (d >> t) & 1) for t in range(n0)]
        Ts = colex_subsets(m, D)
        store = {}
        per = []
        for cc in range(wp):
            Fy = [0] * (1 << m)
            for rank, T in enumerate(Ts):
                Fy[sum(1 << p for p in T)] = colx[wp * rank + cc]
            for p in range(m):
                bitp = 1 << p
                for y in range(1 << m):
                    if y & bitp:
                        Fy[y] ^= Fy[y ^ bitp]
            per.append(Fy)
        for y in range(1 << m):
            if bin(y).count("1") >= D:
                store[alpha(y, m)] = [per[cc][y] for cc in range(wp)]
            else:
                assert all(per[cc][y] == 0 for cc in range(wp))
    else:
        pc = Circuit()
        xs = [pc.input() for _ in range(n0)]
        heavy = zeta_heavy(pc, xs, m, D, wp)
        pv = {ZERO: 0, ONE: (1 << nd) - 1}
        for t, u in enumerate(xs):
            pv[u] = sum(1 << L for L, d in enumerate(dbs) if (d >> t) & 1)
        for u, node in enumerate(pc.nodes):
            if node[0] == "g":
                pv[u] = _slice(node[1], pv[node[2]], pv[node[3]], (1 << nd) - 1)
        store = {alpha(y, m): [pv[u] for u in heavy[y]] for y in heavy}
    dbpos = {d: L for L, d in enumerate(dbs)}
    # answer address circuit
    ac = Circuit()
    aq = [ac.input() for _ in range(m)]
    addrs, _ = fdh_answer_addresses(ac, aq, m, sets)
    flat = [b for a in addrs for b in a]
    # reconstruction circuit
    rc = Circuit()
    lc = LC(rc)
    cbits = [(rc.input(), 0) for _ in range(cb)]
    rv = [(rc.input(), 0) for _ in range(m)]
    rz = [(rc.input(), 0) for _ in range(m)]
    rq2 = [(rc.input(), 0) for _ in range(m)]
    blocks = [[(rc.input(), 0) for _ in range(wp)] for _ in range(2 * len(sets))]
    rho = build_fdh_predicates(lc, D, rv, rz, rq2)
    cur = fdh_accumulate(lc, blocks, [rho[j][E] for j in range(2) for E in sets])
    for bit in range(cb):
        cur = [lc.MUX(cbits[bit], cur[2 * t], cur[2 * t + 1]) for t in range(len(cur) // 2)]
    out = cur[0]
    assert out[1] == 0
    nl = len(lanes_spec)
    mask = (1 << nl) - 1
    cols = {}
    colsets = {u: 0 for u in [l[0] for l in cbits + rv + rz + rq2] + [l[0] for b in blocks for l in b]}
    want = 0
    qcache, acache = {}, {}
    for L, (i, zv, d) in enumerate(lanes_spec):
        s = i >> cb
        if s not in qcache:
            qcache[s] = qc.evaluate([(s >> b) & 1 for b in range(len(s_w))] + [0] * m, v_w)
        vv = qcache[s]
        q1 = [(zv >> p) & 1 for p in range(m)]
        q2 = [q1[p] ^ vv[p] for p in range(m)]
        inputs = {}
        for b in range(cb):
            inputs[cbits[b][0]] = (i >> b) & 1
        for p in range(m):
            inputs[rv[p][0]] = vv[p]
            inputs[rz[p][0]] = q1[p]
            inputs[rq2[p][0]] = q2[p]
        for j, q in enumerate((q1, q2)):
            key = tuple(q)
            if key not in acache:
                bits = ac.evaluate(list(q), flat)
                acache[key] = [sum(bits[t * (m - 1) + k] << k for k in range(m - 1)) for t in range(len(sets))]
            for t, a in enumerate(acache[key]):
                blk = store[a]
                for cc in range(wp):
                    inputs[blocks[j * len(sets) + t][cc][0]] = (blk[cc] >> dbpos[d]) & 1
        for u, bit in inputs.items():
            if bit:
                colsets[u] |= 1 << L
        if (d >> i) & 1:
            want |= 1 << L
    val = {ZERO: 0, ONE: mask}
    val.update(colsets)
    for u, node in enumerate(rc.nodes):
        if node[0] == "g":
            val[u] = _slice(node[1], val[node[2]], val[node[3]], mask)
    assert val[out[0]] == want, ("FDH lane test: wrong output", D, wp)
    bad = odc_scan_pairs(rc, [out[0]], colsets, mask, set(), only) if scan else None
    return nl, bad


def fdh_pred_circuit(D):
    m = 2 * D - 1
    c = Circuit()
    lc = LC(c)
    v = [(c.input(), 0) for _ in range(m)]
    z = [(c.input(), 0) for _ in range(m)]
    q2 = [(c.input(), 0) for _ in range(m)]
    rho = build_fdh_predicates(lc, D, v, z, q2)
    return c, v, z, q2, rho


def fdh_pred_function_test(D, n_lanes, rng):
    """The predicate circuit against its definition rho_{j,E} = [E <= S] AND [|q_j XOR 1_E| >= D] on random lanes
    (S uniform D-subset, z uniform), plus T_{1,E} = [|z XOR 1_E| >= D] for every E (exact for every z)."""
    m, r, C, rw = fdh_dims(D)
    c, v, z, q2, rho = fdh_pred_circuit(D)
    sets = fd_sets(m, r)
    mask = (1 << n_lanes) - 1
    lanes = []
    for _ in range(n_lanes):
        S = sorted(rng.sample(range(m), D))
        lanes.append((sum(1 << p for p in S), rng.getrandbits(m)))
    val = {ZERO: 0, ONE: mask}
    for p in range(m):
        val[v[p][0]] = sum(((sv >> p) & 1) << L for L, (sv, zv) in enumerate(lanes))
        val[z[p][0]] = sum(((zv >> p) & 1) << L for L, (sv, zv) in enumerate(lanes))
        val[q2[p][0]] = val[v[p][0]] ^ val[z[p][0]]
    for u, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[u] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
    for E in sets:
        eb = sum(1 << p for p in E)
        for j in range(2):
            want = 0
            for L, (sv, zv) in enumerate(lanes):
                q = zv if j == 0 else zv ^ sv
                if (eb & sv) == eb and bin(q ^ eb).count("1") >= D:
                    want |= 1 << L
            assert lv(val, rho[j][E], mask) == want, ("predicate", D, j, E)
    return n_lanes * 2 * len(sets)


def fdh_pred_exact_scan(D, batch_size):
    """Exact single-gate scan of the predicate circuit with outputs rho over EVERY lane (S, z), in batches of S:
    per (gate, replacement) pair, a witness in any batch suffices.  Returns the pairs without a witness on any
    lane (an empty result: no gate is removable)."""
    m, r, C, rw = fdh_dims(D)
    c, v, z, q2, rho = fdh_pred_circuit(D)
    outs = [l[0] for j in range(2) for l in rho[j].values()]
    subs = colex_subsets(m, D)
    pairs = None
    for b0 in range(0, len(subs), batch_size):
        cols, mask = pred_lane_cols(D, v, z, q2, subs[b0:b0 + batch_size])
        pairs = odc_scan_pairs(c, outs, cols, mask, set(), pairs)
        if not pairs:
            break
    return sorted(pairs)


def fdh_lanes(D, wp, rng, n_idx, n_z, n_db):
    m, r, C, rw = fdh_dims(D)
    n0 = wp * C
    idxs = list(range(n0)) if n_idx is None else [rng.randrange(n0) for _ in range(n_idx)]
    dbs = [rng.getrandbits(n0) for _ in range(n_db)]
    return [(i, rng.getrandbits(m), dbs[rng.randrange(n_db)]) for i in idxs for _ in range(n_z)]


def fdh_counter_test(D, n_random=0, rng=None):
    """The counter network of counter_count(D) against its specification U_t = [weight(x) >= t], t in [D-r, D+r]:
    exhaustively over every x in {0,1}^m (n_random = 0), or on n_random random x plus every weight class (one x
    per weight, with the ones at random positions).  Also asserts the network size equals counter_count(D)."""
    m, r, C, rw = fdh_dims(D)
    c = Circuit()
    lc = LC(c)
    x = [(c.input(), 0) for _ in range(m)]
    U = build_counters(lc, x, D - r, D + r)
    assert c.size([l[0] for l in U.values()]) == counter_count(D)
    if n_random == 0:
        xs = list(range(1 << m))
    else:
        xs = [rng.getrandbits(m) for _ in range(n_random)]
        for wgt in range(m + 1):
            xs.append(sum(1 << p for p in rng.sample(range(m), wgt)))
    mask = (1 << len(xs)) - 1
    val = {ZERO: 0, ONE: mask}
    for p in range(m):
        val[x[p][0]] = sum(((xv >> p) & 1) << L for L, xv in enumerate(xs))
    for u, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[u] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
    pc = [bin(xv).count("1") for xv in xs]
    for t, l in U.items():
        want = sum(1 << L for L in range(len(xs)) if pc[L] >= t)
        assert lv(val, l, mask) == want, ("counter", D, t)
    return len(xs) * len(U)


def fdh_pred_exhaustive_test(D):
    """The predicate circuit against its definition rho_{j,E} = [E <= S] AND [|q_j XOR 1_E| >= D] on EVERY lane
    (S, z): every D-subset S and every z in {0,1}^m."""
    m, r, C, rw = fdh_dims(D)
    c, v, z, q2, rho = fdh_pred_circuit(D)
    subs = colex_subsets(m, D)
    cols, mask = pred_lane_cols(D, v, z, q2, subs)
    val = {ZERO: 0, ONE: mask}
    val.update(cols)
    for u, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[u] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
    nz = 1 << m
    for E in fd_sets(m, r):
        eb = sum(1 << p for p in E)
        for j in range(2):
            want = 0
            for bi, S in enumerate(subs):
                sv = sum(1 << p for p in S)
                if (eb & sv) != eb:
                    continue
                for zv in range(nz):
                    q = zv if j == 0 else zv ^ sv
                    if bin(q ^ eb).count("1") >= D:
                        want |= 1 << (bi * nz + zv)
            assert lv(val, rho[j][E], mask) == want, ("predicate", D, j, E)
    return len(subs) * nz * 2 * len(fd_sets(m, r))


FDH_PROTO = [(3, 1), (3, 2), (3, 4)]          # whole joint protocol circuit, every index/coin/unit database
FDH_JOINT_ODC = [(3, 1), (3, 2)]              # joint exact scan (query gates set aside: D = 3 is below the theorem)
FDH_COUNT = [(3, 1), (3, 2), (5, 1), (5, 2), (7, 1), (7, 2)]
FDH_COUNT_NOPREP = [(9, 1), (9, 2), (11, 1)]
FDH_LANES = [(5, 2, None, 8, False), (7, 1, None, 2, False), (7, 2, 1500, 1, False), (9, 1, 1500, 1, True)]
FDH_PRED_FUNC = [(9, 192), (11, 128)]
FDH_PARAMS_FOR_TESTS = (11, 13, 15, 17, 19, 21, 23, 25)


def fdh_small_case_test():
    rng = random.Random(20261231)
    out = {}
    for D, wp in FDH_COUNT:
        fdh_count_check(D, wp)
    for D, wp in FDH_COUNT_NOPREP:
        fdh_count_check(D, wp, prep=False)
    out["count_cases"] = len(FDH_COUNT) + len(FDH_COUNT_NOPREP)
    checks = 0
    for D, wp in FDH_PROTO:
        checks += fdh_protocol_test(D, wp, rng)
    out["joint_protocol_checks"] = checks
    for D, wp in FDH_JOINT_ODC:
        P = build_fdh_protocol(D, wp)
        m = 2 * D - 1
        query_nodes = set(range(len(P["idx"]) + m + P["n0"], min(P["q2"])))
        bad = joint_odc(P, query_nodes)
        assert not bad, ("FDH removable gate", D, wp, bad[:5])
    out["joint_odc"] = FDH_JOINT_ODC
    lanes = 0
    for D, wp, n_idx, n_z, ref in FDH_LANES:
        n, _ = fdh_lane_test(D, wp, fdh_lanes(D, wp, rng, n_idx, n_z, 4), rng, scan=False, ref_prep=ref)
        lanes += n
    out["lane_checks"] = lanes
    pc = 0
    for D, nl in FDH_PRED_FUNC:
        pc += fdh_pred_function_test(D, nl, rng)
    out["predicate_checks"] = pc
    cc = 0
    for D in (3, 5, 7, 9):                             # m = 5, 9, 13, 17: every input
        cc += fdh_counter_test(D)
    for D in FDH_PARAMS_FOR_TESTS:                     # listed sizes: random + every weight class
        cc += fdh_counter_test(D, 2048, rng)
    out["counter_checks_exhaustive_m5_9_13_17_plus_listed"] = cc
    out["predicate_exhaustive_checks"] = fdh_pred_exhaustive_test(3) + fdh_pred_exhaustive_test(5)
    assert not fdh_query_scan(7), "query circuit (13, 7): removable gate"
    for D, wp in [(5, 1), (7, 1)]:
        assert not fdh_prep_scan(D, wp), ("prep removable", D, wp)
    assert not fdh_pred_exact_scan(5, 126), "predicate circuit D = 5: removable gate"
    m = 9
    groups, _ = pred_dups(5, [colex_subsets(m, 5)])
    assert not groups, ("functional duplicate / constant in predicate circuit D = 5", groups[:3])
    out["scans"] = "query(13,7) prep(9,5),(13,7) predicates D=5 exact + duplicates D=5 exact"
    return out

# ============================================================================== native points and nominations
FDH_PARAMS = [11, 13, 15, 17, 19, 21, 23, 25]  # D; m = 2D - 1
NOMINATIONS = [
    dict(budget="1n", n=10 ** 19, X=("fdh", 11), a=174942377, Y=("split", 7978051364587700224), b=1),
    dict(budget="1.1n", n=10 ** 19, X=("fdh", 11), a=209930853, Y=("split", 7573661630570561536), b=1),
    dict(budget="2n", n=10 ** 19, X=("fdh", 11), a=524827132, Y=("split", 3934154082205302784), b=1),
    dict(budget="4n", n=10 ** 19, X=("fdh", 21), a=641, Y=("fdh", 19), b=7507),
]
SPLIT_SIZES = sorted({nm[s][1] for nm in NOMINATIONS for s in ("X", "Y") if nm[s][0] == "split"})


def fdh_id(D):
    return "fdh%d_%d" % (2 * D - 1, D)


def split_id(N):
    return "split%d" % N


def _pid(spec):
    return fdh_id(spec[1]) if spec[0] == "fdh" else split_id(spec[1])


def _n0(spec):
    return fdh_counts(spec[1])["n0"] if spec[0] == "fdh" else spec[1]


def all_native_points():
    out = [(fdh_id(D), fdh_point(D)) for D in FDH_PARAMS]
    out += [(split_id(N), split_point(N)) for N in SPLIT_SIZES]
    return out


def native_points():
    """The native points of this submission (exactly those emitted by the size mode)."""
    return [p for _, p in all_native_points()]


def nominations():
    res = []
    for nm in NOMINATIONS:
        for s in ("X", "Y"):
            assert nm[s][0] == "split" or nm[s][1] in FDH_PARAMS
        assert nm["a"] * _n0(nm["X"]) + nm["b"] * _n0(nm["Y"]) >= nm["n"]
        res.append(dict(n=str(nm["n"]), X=_pid(nm["X"]), a=str(nm["a"]), Y=_pid(nm["Y"]), b=str(nm["b"]),
                        budget=nm["budget"]))
    return res


def _fmt_pt(pid, p):
    f = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    s1, s2 = p["servers"]
    enc = lambda k: "p" if k == "perfect" else str(k)
    return {"id": pid, "n0": str(p["n0"]), "s1": [str(s1[k]) for k in f], "s2": [str(s2[k]) for k in f],
            "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": enc(p["kc"]), "kp": enc(p["kp"])}


def fdh_query_tests():
    """The starter's own query-circuit tests applied to m = 2D - 1: invariant (I1)-(I3) on every rank and every
    step, and exhaustive evaluation on every rank and every coin vector, at (13, 7); branch coverage of the listed
    FDH instances by the starter's exhaustive cases."""
    checked = small_case_test(cases=[(13, 7)], regime_cases=())
    rows = branch_coverage_report(target_params=[(2 * D - 1, D) for D in FDH_PARAMS])
    assert all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0)
    for D in FDH_PARAMS:
        m = 2 * D - 1
        c, s, z, v, q2 = build_query(m, D)
        assert c.size(q2 + v) == Q(m, D)
    return checked


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    req = _json.loads(raw) if raw else {"mode": "size", "k": 19}
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()                       # Part II: the starter's query-circuit tests, unchanged
        split = split_small_case_test()                   # Part I: split download selector
        fq = fdh_query_tests()                            # Part III: the query circuit at m = 2D - 1
        fdh = fdh_small_case_test()                       # Part III: FDH protocol, counts, scans
        print(_json.dumps({"mode": "small_case_test", "passed": True, "fd_query_checked": checked, "split": split,
                           "fdh_query_checked": fq, "fdh": fdh}))
    elif mode == "size":
        k = int(req["k"])
        pts = [_fmt_pt(pid, p) for pid, p in all_native_points()]
        noms = [nm for nm in nominations() if nm["n"] == str(10 ** k)]
        print(_json.dumps({"mode": "size", "k": k, "count": len(pts), "pts": pts, "nominations": noms}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
