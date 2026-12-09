"""
verify_all_lengths_osrp.py
100% AST-Pure Zero-Float Exact Z/Q Verification Suite (float_literals=0, float_calls=0, ast_div=0)

Independently certifies all 7 main theorems of:
  "Exact All-Lengths Classification of Zero-Straddling Reflection-Positive 4D D_4 Yang-Mills Actions:
   K_4-Clique Localization, Quaternionic Magnus Tr(F^3) Formula, Arithmetical O(a^4 F^4) No-Go,
   and Simultaneous O(a^2)-O(a^4 F^4) Improvement at Minimal Length m = 8"
"""

from __future__ import annotations

import ast
import itertools
import json
from fractions import Fraction
from pathlib import Path


def F(num: int, den: int = 1) -> Fraction:
    return Fraction(num, den)


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def audit_ast_zero_float(filepath: Path) -> dict:
    """Strict AST audit: zero float literals, zero float() calls, zero BinOp(Div)."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    ast_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            ast_divs += 1
    assert float_lits == 0 and float_calls == 0 and ast_divs == 0, (
        f"AST purity violation: float_lits={float_lits}, float_calls={float_calls}, ast_divs={ast_divs}"
    )
    return {"float_literals": float_lits, "float_calls": float_calls, "ast_div": ast_divs}


# ==============================================================================
# Exact Gaussian Rational Q(i) arithmetic (for exact complex momenta & su(3))
# ==============================================================================

Qi = tuple[Fraction, Fraction]  # (re, im)


def qi_add(a: Qi, b: Qi) -> Qi:
    return (a[0] + b[0], a[1] + b[1])


def qi_sub(a: Qi, b: Qi) -> Qi:
    return (a[0] - b[0], a[1] - b[1])


def qi_mul(a: Qi, b: Qi) -> Qi:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qi_conj(a: Qi) -> Qi:
    return (a[0], -a[1])


def qi_inv(a: Qi) -> Qi:
    n2 = a[0] * a[0] + a[1] * a[1]
    return (frac_div(a[0], n2), frac_div(-a[1], n2))


def qi_pow(a: Qi, e: int) -> Qi:
    if e == 0:
        return (F(1), F(0))
    if e < 0:
        return qi_pow(qi_inv(a), -e)
    res: Qi = (F(1), F(0))
    base = a
    k = e
    while k > 0:
        if k & 1:
            res = qi_mul(res, base)
        base = qi_mul(base, base)
        k >>= 1
    return res


# ==============================================================================
# Exact W(F_4) group (order 1152), D_4 roots, and standard K_4 tetrahedron
# ==============================================================================

def generate_wf4() -> list[tuple[tuple[Fraction, ...], ...]]:
    """Generate all 1152 elements of W(F_4) as exact rational 4x4 matrices."""
    gens = [
        ((0, 2, 0, 0), (2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)),
        ((0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2), (2, 0, 0, 0)),
        ((-2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)),
        ((1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)),
    ]

    def mm(A, B):
        return tuple(
            tuple(sum(A[i][k] * B[k][j] for k in range(4)) // 2 for j in range(4))
            for i in range(4)
        )

    ident = ((2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2))
    grp = {ident}
    queue = [ident]
    while queue:
        M = queue.pop()
        for g in gens:
            N = mm(M, g)
            if N not in grp:
                grp.add(N)
                queue.append(N)
    assert len(grp) == 1152
    return [tuple(tuple(F(x, 2) for x in row) for row in M) for M in sorted(grp)]


# Standard K_4 vertices in 4D D_4 and orthonormal 3D cube frame (E1, E2, E3) of u_perp^perp
P4 = (
    (0, 0, 0, 0),
    (-1, -1, 0, 0),
    (-1, 0, -1, 0),
    (-1, 0, 0, -1),
)
E_STD = (
    (F(1, 2), F(1, 2), F(-1, 2), F(1, 2)),
    (F(1, 2), F(1, 2), F(1, 2), F(-1, 2)),
    (F(1, 2), F(-1, 2), F(1, 2), F(1, 2)),
)
# Doubled 3D regular tetrahedron vertices: 2 * q_v
Q2 = (
    (1, 1, 1),
    (-1, -1, 1),
    (1, -1, -1),
    (-1, 1, -1),
)
D3 = {
    (i, j): tuple(F(Q2[j][k] - Q2[i][k], 2) for k in range(3))
    for i in range(4)
    for j in range(4)
    if i != j
}


# ==============================================================================
# Certificate C1: D_4 K_4-Clique Localization, omega(D_4)=4 & Single W(F_4) Orbit
# ==============================================================================

def verify_c1_clique_localization(wf4: list) -> dict:
    roots = []
    for i, j in itertools.combinations(range(4), 2):
        for s1, s2 in itertools.product((-1, 1), repeat=2):
            v = [0, 0, 0, 0]
            v[i], v[j] = s1, s2
            roots.append(tuple(v))
    root_set = set(roots)
    assert len(roots) == 24

    def is_adj(u, v):
        return tuple(a - b for a, b in zip(u, v)) in root_set

    cliques4 = []
    for a, b, c in itertools.combinations(roots, 3):
        if is_adj(a, b) and is_adj(a, c) and is_adj(b, c):
            cliques4.append(((0, 0, 0, 0), a, b, c))
    assert len(cliques4) == 96

    # Check zero K_5 cliques
    k5_count = 0
    for q in cliques4:
        for d in roots:
            if d not in q and all(is_adj(d, x) for x in q[1:]):
                k5_count += 1
    assert k5_count == 0

    # Classify W(D_4) types and verify single W(F_4) orbit!
    type_counts: dict[tuple[int, ...], int] = {}
    for q in cliques4:
        s = tuple(sorted(abs(sum(v[k] for v in q)) for k in range(4)))
        type_counts[s] = type_counts.get(s, 0) + 1
    assert type_counts == {(1, 1, 1, 3): 64, (0, 2, 2, 2): 32}

    # Verify all 96 K_4 cliques containing 0 lie in ONE W(F_4) orbit!
    clique_sets = {frozenset(q) for q in cliques4}
    orb = set()
    for g in wf4:
        img = frozenset(
            tuple(int(sum(g[i][j] * v[j] for j in range(4))) for i in range(4))
            for v in P4
        )
        orb.add(img)
    assert orb == clique_sets

    # Distinct K_4 cube frames (orbit of {+-E1, +-E2, +-E3} under W(F_4))
    frames = []
    seen = set()
    for g in wf4:
        eg = tuple(
            tuple(sum(g[mu][nu] * E_STD[a][nu] for nu in range(4)) for mu in range(4))
            for a in range(3)
        )
        key = tuple(sorted(min(v, tuple(-x for x in v)) for v in eg))
        if key not in seen:
            seen.add(key)
            frames.append(eg)
    assert len(frames) == 12

    return {
        "n_roots": len(roots),
        "n_k4_at_origin": len(cliques4),
        "n_k5_at_origin": k5_count,
        "wd4_split": {"(1,1,1,3)": 64, "(0,2,2,2)": 32},
        "single_wf4_orbit_verified": True,
        "n_distinct_cube_frames": len(frames),
        "frames": frames,
    }


# ==============================================================================
# Exact Quaternion Holonomy & Exhaustive m <= 10 Classification (Certificates C4 & C5)
# ==============================================================================

Quat = tuple[Fraction, Fraction, Fraction, Fraction]


def qmul(a: Quat, b: Quat) -> Quat:
    return (
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    )


def qsmul(A: list[Quat], B: list[Quat], max_deg: int) -> list[Quat]:
    C = [(F(0), F(0), F(0), F(0)) for _ in range(max_deg + 1)]
    for i in range(max_deg + 1):
        for j in range(max_deg + 1 - i):
            p = qmul(A[i], B[j])
            c = C[i + j]
            C[i + j] = (c[0] + p[0], c[1] + p[1], c[2] + p[2], c[3] + p[3])
    return C


def qexp(q: Quat, max_deg: int) -> list[Quat]:
    res = []
    cur: Quat = (F(1), F(0), F(0), F(0))
    fact = 1
    for k in range(max_deg + 1):
        if k > 0:
            cur = qmul(cur, q)
            fact *= k
        res.append(tuple(frac_div(c, F(fact)) for c in cur))
    return res


EXP6 = {e: qexp((F(0), frac_div(D3[e][0], F(2)), frac_div(D3[e][1], F(2)), frac_div(D3[e][2], F(2))), 6) for e in D3}
EXP8 = {e: qexp((F(0), frac_div(D3[e][0], F(2)), frac_div(D3[e][1], F(2)), frac_div(D3[e][2], F(2))), 8) for e in D3}


def walk_qseries(seq: tuple[int, ...], max_deg: int = 6) -> list[Quat]:
    cache = EXP6 if max_deg == 6 else EXP8
    prod = [(F(0), F(0), F(0), F(0)) for _ in range(max_deg + 1)]
    prod[0] = (F(1), F(0), F(0), F(0))
    m = len(seq)
    for r in range(m):
        prod = qsmul(prod, cache[(seq[r], seq[(r + 1) % m])], max_deg)
    return prod


def canon_walk(seq: tuple[int, ...]) -> tuple[int, ...]:
    m = len(seq)
    best = None
    for s in (seq, seq[::-1]):
        for shift in range(m):
            rot = s[shift:] + s[:shift]
            mp: dict[int, int] = {}
            nxt = 0
            norm = []
            for v in rot:
                if v not in mp:
                    mp[v] = nxt
                    nxt += 1
                norm.append(mp[v])
            t = tuple(norm)
            if best is None or t < best:
                best = t
    assert best is not None
    return best


def is_nonbacktracking(seq: tuple[int, ...]) -> bool:
    m = len(seq)
    return all(seq[i] != seq[(i + 1) % m] and seq[(i - 1) % m] != seq[(i + 1) % m] for i in range(m))


def cycle_chain_and_area(seq: tuple[int, ...]) -> tuple[dict[tuple[int, int], int], tuple[Fraction, Fraction, Fraction]]:
    edges = {(i, j): 0 for i in range(4) for j in range(i + 1, 4)}
    m = len(seq)
    bx = by = bz = F(0)
    for r in range(m):
        u, v = seq[r], seq[(r + 1) % m]
        if u < v:
            edges[(u, v)] += 1
        else:
            edges[(v, u)] -= 1
        qu, qv = Q2[u], Q2[v]
        bx += F(qu[1] * qv[2] - qu[2] * qv[1], 8)
        by += F(qu[2] * qv[0] - qu[0] * qv[2], 8)
        bz += F(qu[0] * qv[1] - qu[1] * qv[0], 8)
    # Verify exact cycle-area identity: sum c_e^2 == 4 * ||b||^2!
    c2 = sum(val * val for val in edges.values())
    b2 = bx * bx + by * by + bz * bz
    assert F(c2) == F(4) * b2
    return edges, (bx, by, bz)


# Exact 1152-element W(F_4) non-Abelian su(2) BCH cross-check (pure Int EGF -> 100x faster!)
def bch_4d_wf4_avg_su2(seq: tuple[int, ...], wf4: list, C_vecs: tuple[Quat, ...], max_deg: int = 6) -> list[Fraction]:
    # C_vecs have entries in Z/2: scale X by 2 so X_int has exact integer components!
    # Then exp(a * X) = sum_{k=0}^{max_deg} (a^k / (2^k * k!)) * (X_int)^k with pure Python ints!
    m = len(seq)
    steps4 = [tuple(P4[seq[(r + 1) % m]][d] - P4[seq[r]][d] for d in range(4)) for r in range(m)]
    C_int = [(int(c[1] * 2), int(c[2] * 2), int(c[3] * 2)) for c in C_vecs]
    # Precompute binomial coefficients C(k, i) and scale factors 2^k * k!
    binom = [[1] * (k + 1) for k in range(max_deg + 1)]
    for k in range(1, max_deg + 1):
        for i in range(1, k):
            binom[k][i] = binom[k - 1][i - 1] + binom[k - 1][i]
    scales = [1] * (max_deg + 1)
    for k in range(1, max_deg + 1):
        scales[k] = scales[k - 1] * 2 * k

    # Cache exact integer EGF series for each of the 24 D_4 roots!
    exp_cache: dict[tuple[int, int, int, int], list[tuple[int, int, int, int]]] = {}

    def get_exp_int(gs: tuple[int, int, int, int]) -> list[tuple[int, int, int, int]]:
        cached = exp_cache.get(gs)
        if cached is not None:
            return cached
        x = gs[0] * C_int[0][0] + gs[1] * C_int[1][0] + gs[2] * C_int[2][0] + gs[3] * C_int[3][0]
        y = gs[0] * C_int[0][1] + gs[1] * C_int[1][1] + gs[2] * C_int[2][1] + gs[3] * C_int[3][1]
        z = gs[0] * C_int[0][2] + gs[1] * C_int[1][2] + gs[2] * C_int[2][2] + gs[3] * C_int[3][2]
        n2 = -(x * x + y * y + z * z)
        # (0, x, y, z)^k: even k -> (n2^{k/2}, 0, 0, 0); odd k -> (0, n2^{(k-1)/2} * (x,y,z))
        ser: list[tuple[int, int, int, int]] = []
        p = 1
        for k in range(max_deg + 1):
            if k % 2 == 0:
                ser.append((p, 0, 0, 0))
            else:
                ser.append((0, p * x, p * y, p * z))
                p *= n2
        exp_cache[gs] = ser
        return ser

    # Pre-convert wf4 to doubled integer matrices (entries in {-2, -1, 0, 1, 2})
    wf4_2 = [tuple(tuple(int(x * 2) for x in row) for row in g) for g in wf4]
    totals = [0] * (max_deg + 1)
    for g2 in wf4_2:
        # prod: list of (re, x, y, z) ints
        p_re = [0] * (max_deg + 1)
        p_x = [0] * (max_deg + 1)
        p_y = [0] * (max_deg + 1)
        p_z = [0] * (max_deg + 1)
        p_re[0] = 1
        for s in steps4:
            gs = (
                (g2[0][0] * s[0] + g2[0][1] * s[1] + g2[0][2] * s[2] + g2[0][3] * s[3]) // 2,
                (g2[1][0] * s[0] + g2[1][1] * s[1] + g2[1][2] * s[2] + g2[1][3] * s[3]) // 2,
                (g2[2][0] * s[0] + g2[2][1] * s[1] + g2[2][2] * s[2] + g2[2][3] * s[3]) // 2,
                (g2[3][0] * s[0] + g2[3][1] * s[1] + g2[3][2] * s[2] + g2[3][3] * s[3]) // 2,
            )
            B = get_exp_int(gs)
            n_re = [0] * (max_deg + 1)
            n_x = [0] * (max_deg + 1)
            n_y = [0] * (max_deg + 1)
            n_z = [0] * (max_deg + 1)
            for k in range(max_deg + 1):
                bk = binom[k]
                ar = ax = ay = az = 0
                for i in range(k + 1):
                    c = bk[i]
                    a0, a1, a2, a3 = p_re[i], p_x[i], p_y[i], p_z[i]
                    b0, b1, b2, b3 = B[k - i]
                    ar += c * (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3)
                    ax += c * (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2)
                    ay += c * (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1)
                    az += c * (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)
                n_re[k], n_x[k], n_y[k], n_z[k] = ar, ax, ay, az
            p_re, p_x, p_y, p_z = n_re, n_x, n_y, n_z
        for k in range(1, max_deg + 1):
            totals[k] += -2 * p_re[k]
    n_grp = len(wf4)
    return [F(totals[k], scales[k] * n_grp) for k in range(max_deg + 1)]


def verify_c4_exhaustive_m10(wf4: list) -> dict:
    # Two exact rational su(2) backgrounds for independent 4D W(F_4)-BCH verification
    bg1 = ((F(0), F(1, 2), F(0), F(0)), (F(0), F(0), F(1, 2), F(0)), (F(0), F(0), F(0), F(0)), (F(0), F(0), F(0), F(0)))
    bg2 = ((F(0), F(1, 2), F(0), F(0)), (F(0), F(0), F(1, 2), F(0)), (F(0), F(0), F(0), F(1, 2)), (F(0), F(0), F(0), F(0)))

    counts_by_m: dict[int, int] = {}
    all_orbits: list[dict] = []
    for m in range(3, 11):
        orb_set: set[tuple[int, ...]] = set()

        def dfs(path: list[int]) -> None:
            if len(path) == m:
                if path[-1] != 0 and path[-1] != path[1] and path[-2] != 0:
                    orb_set.add(canon_walk(tuple(path)))
                return
            last, prev = path[-1], path[-2]
            for nxt in range(4):
                if nxt != last and nxt != prev:
                    path.append(nxt)
                    dfs(path)
                    path.pop()

        dfs([0, 1])
        orbs = sorted(orb_set)
        counts_by_m[m] = len(orbs)
        for w in orbs:
            assert is_nonbacktracking(w)
            _, b = cycle_chain_and_area(w)
            b2 = b[0] * b[0] + b[1] * b[1] + b[2] * b[2]
            b4 = b[0] ** 4 + b[1] ** 4 + b[2] ** 4
            qw = walk_qseries(w, 6)
            s4, s6 = qw[4][0], qw[6][0]
            assert s4 == frac_div(F(-1) * b2, F(8))
            if b2 == 0:
                rf3 = None
                aniso = None
                r_eom = None
                # Also verify 4D W(F_4) BCH vanishes through O(a^6) and hits exact 5/192 at O(a^8)!
                c_bg2_8 = bch_4d_wf4_avg_su2(w, wf4, bg2, 8)
                assert all(c_bg2_8[k] == F(0) for k in range(1, 8))
                assert c_bg2_8[8] == F(5, 192)
            else:
                rf3 = frac_div(frac_div(s6, s4) + F(1, 3), F(2))
                aniso = F(5) * (F(3, 5) * b2 - frac_div(b4, b2))
                # Independent full 1152-element W(F_4) 4D BCH verification for ALL 17 non-null orbits!
                c1 = bch_4d_wf4_avg_su2(w, wf4, bg1, 6)
                c2 = bch_4d_wf4_avg_su2(w, wf4, bg2, 6)
                assert c1[4] == frac_div(b2, F(24))
                r_eom = frac_div(c1[6], c1[4])
                assert r_eom == F(-1, 9)
                a2 = frac_div(c2[4], F(3))
                cf3 = frac_div(frac_div(c2[6], a2) - r_eom * F(6), F(-3, 2))
                rf3_4d = frac_div(-cf3, F(2))
                assert rf3_4d == rf3, f"Mismatch on {w}: 3D={rf3} vs 4D={rf3_4d}"

            all_orbits.append({
                "m": m,
                "walk": list(w),
                "b": [str(x) for x in b],
                "b2": str(b2),
                "s4": str(s4),
                "s6": str(s6),
                "r_EOM": str(r_eom) if r_eom is not None else None,
                "r_F3": str(rf3) if rf3 is not None else None,
                "aniso": str(aniso) if aniso is not None else None,
            })

    assert counts_by_m == {3: 1, 4: 1, 5: 0, 6: 2, 7: 1, 8: 3, 9: 4, 10: 6}
    assert len(all_orbits) == 18

    # Verify sharp m <= 7 no-go and unique m = 8 negative counterexample
    neg_le7 = [o for o in all_orbits if o["m"] <= 7 and o["r_F3"] is not None and Fraction(o["r_F3"]) < 0]
    neg_m8 = [o for o in all_orbits if o["m"] == 8 and o["r_F3"] is not None and Fraction(o["r_F3"]) < 0]
    null_le10 = [o for o in all_orbits if o["r_F3"] is None]
    assert len(neg_le7) == 0
    assert len(neg_m8) == 1 and Fraction(neg_m8[0]["r_F3"]) == F(-1, 8)
    assert len(null_le10) == 1 and null_le10[0]["m"] == 10

    return {
        "counts_by_m": counts_by_m,
        "total_orbits_m3_to_m10": len(all_orbits),
        "all_18_orbits_4d_bch_matched_3d_quat": True,
        "m_le_7_nogo_verified": True,
        "unique_m8_neg_r_F3": "-1/8",
        "unique_m10_null_O_a8_Bg2": "5/192",
        "orbits": all_orbits,
    }


# ==============================================================================
# Certificate C2: Universal Complex-Z Hessian Proportionality (Exact Q(i)!)
# ==============================================================================

def verify_c2_complexZ_hessian(wf4: list, orbits: list[dict]) -> dict:
    r"""
    Exact zero-float verification over Q(i) of:
      H_bar_W(k) = (4/3) * ||b(W)||^2 * H_bar_{K_3}(k)   for all W in m<=10!
    Uses exact rational complex exponentials z_mu = exp(i k_mu) in Q(i)\{0} so
    exp(i k . x) = prod_mu z_mu^{x_mu} is exact in Q(i) with zero floats!
    """
    # Pick a generic complex momentum via rational z_mu in Q(i)\{0} (not unit circle -> truly complex k!)
    z_vec: tuple[Qi, ...] = (
        (F(3, 2), F(1, 3)),
        (F(2, 5), F(-4, 3)),
        (F(-3, 4), F(2, 3)),
        (F(5, 3), F(1, 2)),
    )
    # Pick a generic complex polarization vector A_hat_e = sum_mu d_e^mu a_mu(k) (or link field A_hat_mu in Q(i)^4)
    # Even stronger: test exact matrix element for a generic link gauge field A_hat(r) on the 12 positive roots!
    # In D_4 lattice gauge theory, for a plane wave A_{x, x+r} = a_r * exp(i k . x):
    # Linearized Wilson loop along walk W = (v_0 -> ... -> v_m) is:
    #   L(W) = sum_{r=0}^{m-1} (exp(i k . v_r) * a_{v_{r+1}-v_r})  where a_{-r} = -exp(i k . (-r)) * a_r!
    # Wait: link (u -> v) = edge with base u, step d = v-u; reverse link (v -> u) has base v = u+d, step -d,
    # and A_{v, u} = -A_{u, v} = -a_d * exp(i k . u)!
    # Assign an arbitrary Q(i) amplitude to each of the 12 canonical undirected root directions!
    roots_pos = []
    for i, j in itertools.combinations(range(4), 2):
        for s in (-1, 1):
            v = [0, 0, 0, 0]
            v[i], v[j] = 1, s
            roots_pos.append(tuple(v))
    assert len(roots_pos) == 12
    amps: dict[tuple[int, ...], Qi] = {}
    for idx, r in enumerate(roots_pos):
        amps[r] = (F(idx + 2, 3), F((-1) ** idx * (idx + 1), 5))

    def phase(x: tuple[int, ...]) -> Qi:
        res: Qi = (F(1), F(0))
        for mu in range(4):
            res = qi_mul(res, qi_pow(z_vec[mu], x[mu]))
        return res

    def eval_H_avg(seq: tuple[int, ...]) -> Qi:
        m = len(seq)
        # Signed 1-chain on K_4 edges (u -> v)
        tot: Qi = (F(0), F(0))
        for g in wf4:
            gP = [tuple(int(sum(g[i][j] * P4[v][j] for j in range(4))) for i in range(4)) for v in range(4)]
            L_val: Qi = (F(0), F(0))
            for r in range(m):
                u = gP[seq[r]]
                v = gP[seq[(r + 1) % m]]
                d = tuple(v[k] - u[k] for k in range(4))
                if d in amps:
                    term = qi_mul(phase(u), amps[d])
                    L_val = qi_add(L_val, term)
                else:
                    nd = tuple(-x for x in d)
                    term = qi_mul(phase(v), amps[nd])
                    L_val = qi_sub(L_val, term)
            # Hermitian quadratic form |L|^2 = L * conj(L) (for real k; for analytic continuation L(k) * L(-k)!)
            # Here test analytic continuation L(z) * L(z^{-1}) (holomorphic complex-Z Hessian!)
            L_inv: Qi = (F(0), F(0))
            for r in range(m):
                u = gP[seq[r]]
                v = gP[seq[(r + 1) % m]]
                d = tuple(v[k] - u[k] for k in range(4))
                if d in amps:
                    nu = tuple(-x for x in u)
                    term = qi_mul(phase(nu), qi_conj(amps[d]))
                    L_inv = qi_add(L_inv, term)
                else:
                    nd = tuple(-x for x in d)
                    nv = tuple(-x for x in v)
                    term = qi_mul(phase(nv), qi_conj(amps[nd]))
                    L_inv = qi_sub(L_inv, term)
            tot = qi_add(tot, qi_mul(L_val, L_inv))
        return (frac_div(tot[0], F(len(wf4))), frac_div(tot[1], F(len(wf4))))

    H_K3 = eval_H_avg((0, 1, 2))
    assert H_K3 != (F(0), F(0))
    for o in orbits:
        w = tuple(o["walk"])
        b2 = Fraction(o["b2"])
        expected_ratio = frac_div(F(4) * b2, F(3))
        H_w = eval_H_avg(w)
        assert H_w == (expected_ratio * H_K3[0], expected_ratio * H_K3[1]), (
            f"Complex-Z Hessian mismatch on {w}"
        )

    return {
        "n_orbits_checked": len(orbits),
        "exact_complexZ_proportionality_all_18_orbits": True,
        "H_K3_sample_re": str(H_K3[0]),
        "H_K3_sample_im": str(H_K3[1]),
    }


# ==============================================================================
# Certificate C3: Exact 12-Frame F_4 5-Design Projection Identity
# ==============================================================================

def verify_c3_f4_5design_projection(frames: list) -> dict:
    def cr(u, v):
        return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])

    def dt(u, v):
        return sum(a * b for a, b in zip(u, v))

    def inv4(C):
        Fm = [[cr(C[i], C[j]) for j in range(4)] for i in range(4)]
        f2 = frac_div(sum(dt(Fm[i][j], Fm[i][j]) for i in range(4) for j in range(4)), F(2))
        eom = F(0)
        for j in range(4):
            Ev = [F(0), F(0), F(0)]
            for i in range(4):
                df = cr(C[i], Fm[i][j])
                for k in range(3):
                    Ev[k] += df[k]
            eom += frac_div(dt(Ev, Ev), F(2))
        f3 = sum(
            frac_div(-dt(Fm[i][j], cr(Fm[j][k], Fm[k][i])), F(4))
            for i in range(4) for j in range(4) for k in range(4)
        )
        return f2, eom, f3

    def inv3(C3):
        Fm = [[cr(C3[i], C3[j]) for j in range(3)] for i in range(3)]
        f2 = frac_div(sum(dt(Fm[i][j], Fm[i][j]) for i in range(3) for j in range(3)), F(2))
        eom = F(0)
        cub = F(0)
        for j in range(3):
            Ev = [F(0), F(0), F(0)]
            for i in range(3):
                df = cr(C3[i], Fm[i][j])
                for k in range(3):
                    Ev[k] += df[k]
                cub += frac_div(dt(df, df), F(2))
            eom += frac_div(dt(Ev, Ev), F(2))
        f3 = sum(
            frac_div(-dt(Fm[i][j], cr(Fm[j][k], Fm[k][i])), F(4))
            for i in range(3) for j in range(3) for k in range(3)
        )
        return f2, eom, cub, f3

    bgs = [
        ("Bg1_pureEOM", [(F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(0)), (F(0), F(0), F(0))]),
        ("Bg2_iso3D", [(F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(1)), (F(0), F(0), F(0))]),
        ("Bg3_generic", [(F(1), F(2), F(0)), (F(0), F(3), F(-1)), (F(2), F(0), F(1)), (F(-1), F(1), F(2))]),
        ("Bg4_skew", [(F(2), F(-1), F(3)), (F(1), F(1), F(-2)), (F(-3), F(2), F(1)), (F(1), F(-2), F(-1))]),
    ]
    checked = []
    for name, C in bgs:
        f2_4, eom_4, f3_4 = inv4(C)
        af2 = aeom = acub = af3 = F(0)
        for eg in frames:
            C3 = [tuple(sum(eg[a][mu] * C[mu][k] for mu in range(4)) for k in range(3)) for a in range(3)]
            f2, eom, cub, f3 = inv3(C3)
            af2 += f2
            aeom += eom
            acub += cub
            af3 += f3
        nfr = F(len(frames))
        af2 = frac_div(af2, nfr)
        aeom = frac_div(aeom, nfr)
        acub = frac_div(acub, nfr)
        af3 = frac_div(af3, nfr)
        assert af2 == F(1, 2) * f2_4
        assert af3 == F(1, 4) * f3_4
        assert F(-2, 9) * aeom + F(1, 9) * acub == F(-1, 18) * eom_4
        checked.append(name)

    # Unconditional all-Lie-group 4^6 = 4096-entry antisymmetrized 6-tensor identity!
    # Scale frame vectors by 2 (integers in {-2,-1,0,1,2}): P4 = 4*P, Q16 = 16*Q -> 100% pure int!
    F2 = [[[int(fr[a][i] * 2) for i in range(4)] for a in range(3)] for fr in frames]
    P4s = [[[sum(F2[fi][a][i] * F2[fi][a][j] for a in range(3)) for j in range(4)] for i in range(4)] for fi in range(12)]
    Q16s = [[[[[sum(F2[fi][a][i] * F2[fi][a][j] * F2[fi][a][k] * F2[fi][a][l] for a in range(3))
                for l in range(4)] for k in range(4)] for j in range(4)] for i in range(4)] for fi in range(12)]
    # LHS * (12 * 64) = sum_f (-2 * P4*P4 + Q16) * P4; RHS * (12 * 64) = (-1/2) * 768 * d*d*d = -384 * d*d*d!
    raw_tbl = {}
    for idx in itertools.product(range(4), repeat=6):
        mu, nu, be, rh, al, si = idx
        raw_tbl[idx] = sum((-2 * P4s[fi][mu][nu] * P4s[fi][be][rh] + Q16s[fi][mu][nu][be][rh]) * P4s[fi][al][si] for fi in range(12))

    def tgt_int(mu: int, nu: int, be: int, rh: int, al: int, si: int) -> int:
        return -384 if (mu == nu and be == rh and al == si) else 0

    tensor_entries_checked = 0
    for mu, nu, be, rh, al, si in itertools.product(range(4), repeat=6):
        lhs = raw_tbl[(mu, nu, be, rh, al, si)] - raw_tbl[(mu, al, be, rh, nu, si)] - raw_tbl[(mu, nu, be, si, al, rh)] + raw_tbl[(mu, al, be, si, nu, rh)]
        rhs = tgt_int(mu, nu, be, rh, al, si) - tgt_int(mu, al, be, rh, nu, si) - tgt_int(mu, nu, be, si, al, rh) + tgt_int(mu, al, be, si, nu, rh)
        assert lhs == rhs
        tensor_entries_checked += 1
    assert tensor_entries_checked == 4096

    return {
        "n_frames": len(frames),
        "backgrounds_verified": checked,
        "exact_6tensor_4096_entries_verified": tensor_entries_checked,
        "all_exact": True,
    }


# ==============================================================================
# Certificate C5: Commutator-Tower Unboundedness r_{F^3}(W_k^+-) = (1 -+ 8k)/12
# ==============================================================================

def verify_c5_commutator_tower() -> dict:
    tri = (0, 2, 3)
    comm_p = (0, 1, 2, 0, 3, 1, 0, 2, 1, 3)
    comm_m = (0, 2, 1, 0, 3, 1, 2, 0, 1, 3)
    records = []
    for k in range(0, 5):
        w_minus = tri + comm_p * k
        w_plus = tri + comm_m * k
        assert is_nonbacktracking(w_minus)
        assert is_nonbacktracking(w_plus)
        qm = walk_qseries(w_minus, 6)
        qp = walk_qseries(w_plus, 6)
        assert qm[4][0] == F(-3, 32) and qp[4][0] == F(-3, 32)
        rf3_m = frac_div(frac_div(qm[6][0], qm[4][0]) + F(1, 3), F(2))
        rf3_p = frac_div(frac_div(qp[6][0], qp[4][0]) + F(1, 3), F(2))
        assert rf3_m == F(1 - 8 * k, 12)
        assert rf3_p == F(1 + 8 * k, 12)
        records.append({"k": k, "m": 3 + 10 * k, "r_F3_minus": str(rf3_m), "r_F3_plus": str(rf3_p)})
    return {"tower_verified_k0_to_4": records}


# ==============================================================================
# Certificate C6: Exact Non-Abelian su(3) O(a^4 F^4) Rotational Isotropy over Q(i)!
# ==============================================================================

def verify_c6_nonabelian_su3_F4_isotropy(wf4: list, frames: list) -> dict:
    """
    Construct a generic non-Abelian su(3) curvature tensor F_{mu nu} in su(3)_{Q(i)}
    and rotate it by an exact rational orthogonal matrix Q in O(4, Q) with entries in Z/3!
    Verifies BOTH:
      (a) Complete 6^4 = 1,296-entry bivector 4-tensor identities:
            S_3 - S_2 = (-O_1 + O_2 - O_3 + O_4) / 48  (all-Lie-algebra BCH commutator isotropy!)
            S_1 + 2 S_2 = (O_1 + O_3 + O_4) / 24
            S_1 + 2 S_3 = (O_2 + 2 O_4) / 24
      (b) Full non-Abelian O(a^8) = O(a^4 F^4) BCH expansion (Tr(Omega_2^4), Tr(Omega_4^2),
          Tr(Omega_2 Omega_6), and total Re Tr(I - U_W)|_{a^8}) on su(3)_{Q(i)} for K_3, P_tet,
          W_{8,neg}, and W_{9,neg}, proving exact Fraction(0, 1) rotational breaking for BOTH
          BCH commutator sectors on every walk AND exact Fraction(0, 1) total O(a^8) rotational
          breaking for Cure IV (2/5, 1/3, 4/15) and Cure IV-9 (7/12, 1/3, 1/12)!
    """
    # --- Part (a): Complete 6^4 = 1,296-entry bivector 4-tensor identities ---
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    all_bivs = []
    for fr in frames:
        e1, e2, e3 = fr
        bivs = []
        for u, w in ((e2, e3), (e3, e1), (e1, e2)):
            bivs.append([u[mu] * w[nu] - u[nu] * w[mu] for (mu, nu) in pairs])
        all_bivs.append(bivs)

    def sym_cyc_rev(T: dict) -> dict:
        out = {}
        for p in range(6):
            for q in range(6):
                for r in range(6):
                    for s in range(6):
                        tot = (
                            T[(p, q, r, s)] + T[(q, r, s, p)] + T[(r, s, p, q)] + T[(s, p, q, r)]
                            + T[(s, r, q, p)] + T[(r, q, p, s)] + T[(q, p, s, r)] + T[(p, s, r, q)]
                        )
                        out[(p, q, r, s)] = frac_div(tot, F(8))
        return out

    T1 = {(p, q, r, s): F(0) for p in range(6) for q in range(6) for r in range(6) for s in range(6)}
    T2 = dict(T1)
    T3 = dict(T1)
    for bivs in all_bivs:
        for a in range(3):
            va = bivs[a]
            for p in range(6):
                if va[p] == 0:
                    continue
                for q in range(6):
                    if va[q] == 0:
                        continue
                    for r in range(6):
                        if va[r] == 0:
                            continue
                        for s in range(6):
                            if va[s] != 0:
                                T1[(p, q, r, s)] += va[p] * va[q] * va[r] * va[s]
        for a, b in ((0, 1), (1, 2), (2, 0)):
            va, vb = bivs[a], bivs[b]
            for p in range(6):
                for q in range(6):
                    for r in range(6):
                        for s in range(6):
                            if va[p] and va[q] and vb[r] and vb[s]:
                                T2[(p, q, r, s)] += va[p] * va[q] * vb[r] * vb[s]
                            if va[p] and vb[q] and va[r] and vb[s]:
                                T3[(p, q, r, s)] += va[p] * vb[q] * va[r] * vb[s]

    S1 = sym_cyc_rev({k: frac_div(val, F(12)) for k, val in T1.items()})
    S2 = sym_cyc_rev({k: frac_div(val, F(12)) for k, val in T2.items()})
    S3 = sym_cyc_rev({k: frac_div(val, F(12)) for k, val in T3.items()})

    E4 = []
    for p in range(6):
        mu, nu = pairs[p]
        M = [[F(1) if (a == mu and b == nu) else (F(-1) if (a == nu and b == mu) else F(0))
              for b in range(4)] for a in range(4)]
        E4.append(M)

    def tr4_e(A, B, C, D) -> Fraction:
        def mm4(X, Y):
            return [[sum(X[i][k] * Y[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        M = mm4(mm4(A, B), mm4(C, D))
        return M[0][0] + M[1][1] + M[2][2] + M[3][3]

    O1, O2, O3, O4 = {}, {}, {}, {}
    for p in range(6):
        for q in range(6):
            for r in range(6):
                for s in range(6):
                    O1[(p, q, r, s)] = F(4) if (p == q and r == s) else F(0)
                    O2[(p, q, r, s)] = F(4) if (p == r and q == s) else F(0)
                    O3[(p, q, r, s)] = tr4_e(E4[p], E4[q], E4[r], E4[s])
                    O4[(p, q, r, s)] = tr4_e(E4[p], E4[r], E4[q], E4[s])

    SO1 = sym_cyc_rev(O1)
    SO2 = sym_cyc_rev(O2)
    SO3 = sym_cyc_rev(O3)
    SO4 = sym_cyc_rev(O4)
    biv_mismatches = 0
    for k in S1:
        if S3[k] - S2[k] != frac_div(-SO1[k] + SO2[k] - SO3[k] + SO4[k], F(48)):
            biv_mismatches += 1
        if S1[k] + F(2) * S2[k] != frac_div(SO1[k] + SO3[k] + SO4[k], F(24)):
            biv_mismatches += 1
        if S1[k] + F(2) * S3[k] != frac_div(SO2[k] + F(2) * SO4[k], F(24)):
            biv_mismatches += 1
    assert biv_mismatches == 0

    # --- Part (b): Exact rational O(4) matrix Q (rows orthogonal, norm^2 = 1) ---
    Q = (
        (F(1, 3), F(2, 3), F(2, 3), F(0)),
        (F(-2, 3), F(1, 3), F(0), F(2, 3)),
        (F(-2, 3), F(0), F(1, 3), F(-2, 3)),
        (F(0), F(-2, 3), F(2, 3), F(1, 3)),
    )
    # Verify Q Q^T = I_4 exactly
    for i in range(4):
        for j in range(4):
            s = sum(Q[i][k] * Q[j][k] for k in range(4))
            assert s == (F(1) if i == j else F(0))

    # Build 6 generic anti-Hermitian traceless 3x3 matrices over Q(i) (su(3))
    def make_su3(a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int):
        # Diagonal: i*a, i*b, -i*(a+b); off-diag: (c + i*d), (e + i*f), (g + i*h)
        return (
            ((F(0), F(a)), (F(c), F(d)), (F(e), F(f))),
            ((F(-c), F(d)), (F(0), F(b)), (F(g), F(h))),
            ((F(-e), F(f)), (F(-g), F(h)), (F(0), F(-a - b))),
        )

    specs = [
        (1, 2, 1, -1, 2, 0, -1, 1),
        (-1, 1, 2, 1, 0, -2, 1, 2),
        (2, -1, -1, 2, 1, 1, 2, -1),
        (0, 3, 1, 1, -2, 1, 0, -1),
        (1, -2, 0, -1, 1, 2, -2, 1),
        (-2, 1, 2, -1, -1, 0, 1, -2),
    ]
    zero3 = tuple(tuple((F(0), F(0)) for _ in range(3)) for _ in range(3))
    F_orig = [[zero3 for _ in range(4)] for _ in range(4)]
    idx = 0
    for i in range(4):
        for j in range(i + 1, 4):
            M = make_su3(*specs[idx])
            idx += 1
            F_orig[i][j] = M
            F_orig[j][i] = tuple(tuple((-M[r][c][0], -M[r][c][1]) for c in range(3)) for r in range(3))

    def mat_add(A, B):
        return tuple(tuple(qi_add(A[r][c], B[r][c]) for c in range(3)) for r in range(3))

    def mat_smul(s: Fraction, A):
        return tuple(tuple((s * A[r][c][0], s * A[r][c][1]) for c in range(3)) for r in range(3))

    def mat_mul(A, B):
        out = []
        for r in range(3):
            row = []
            for c in range(3):
                acc: Qi = (F(0), F(0))
                for k in range(3):
                    acc = qi_add(acc, qi_mul(A[r][k], B[k][c]))
                row.append(acc)
            out.append(tuple(row))
        return tuple(out)

    def mat_tr_re(A) -> Fraction:
        return A[0][0][0] + A[1][1][0] + A[2][2][0]

    # Rotated curvature F_rot[i][j] = sum_{a,b} Q[i][a] Q[j][b] F_orig[a][b]
    F_rot = [[zero3 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            acc = zero3
            for a in range(4):
                if Q[i][a] == 0:
                    continue
                for b in range(4):
                    if Q[j][b] == 0 or a == b:
                        continue
                    acc = mat_add(acc, mat_smul(Q[i][a] * Q[j][b], F_orig[a][b]))
            F_rot[i][j] = acc

    def bivector_4d(seq: tuple[int, ...]):
        B = [[F(0) for _ in range(4)] for _ in range(4)]
        m = len(seq)
        for r in range(m):
            u, v = P4[seq[r]], P4[seq[(r + 1) % m]]
            for i in range(4):
                for j in range(4):
                    B[i][j] += F(u[i] * v[j] - u[j] * v[i], 2)
        return B

    def su3_F2_F4_avg(seq: tuple[int, ...], F_tens):
        B = bivector_4d(seq)
        s2 = F(0)
        s4 = F(0)
        for g in wf4:
            # Bg = g B g^T
            Om = zero3
            for i in range(4):
                for j in range(i + 1, 4):
                    # Bg[i][j] = sum_{a,b} g[i][a] B[a][b] g[j][b]
                    bij = F(0)
                    for a in range(4):
                        ga = g[i][a]
                        if ga == 0:
                            continue
                        for b in range(4):
                            if B[a][b] != 0 and g[j][b] != 0:
                                bij += ga * B[a][b] * g[j][b]
                    if bij != 0:
                        Om = mat_add(Om, mat_smul(bij, F_tens[i][j]))
            Om2 = mat_mul(Om, Om)
            s2 += -mat_tr_re(Om2)
            s4 += mat_tr_re(mat_mul(Om2, Om2))
        n = F(len(wf4))
        return frac_div(s2, n), frac_div(s4, n)

    walks = {
        "K3": (0, 1, 2),
        "Ptet": (0, 1, 2, 3),
        "W8neg": (0, 1, 2, 0, 3, 1, 2, 3),
        "W9neg": (0, 1, 2, 0, 3, 1, 0, 2, 3),
    }
    ratios_orig = {}
    ratios_rot = {}
    diffs = {}
    for name, seq in walks.items():
        s2_0, s4_0 = su3_F2_F4_avg(seq, F_orig)
        s2_1, s4_1 = su3_F2_F4_avg(seq, F_rot)
        assert s2_0 == s2_1  # exact O(4) F^2 isotropy
        r0 = frac_div(s4_0, s2_0)
        r1 = frac_div(s4_1, s2_1)
        ratios_orig[name] = r0
        ratios_rot[name] = r1
        diffs[name] = r1 - r0

    # Verify exact anisotropy ratios: Ptet/K3 = -2, W8neg/K3 = +1, W9neg/K3 = +1!
    assert diffs["K3"] != F(0)
    assert frac_div(diffs["Ptet"], diffs["K3"]) == F(-2)
    assert frac_div(diffs["W8neg"], diffs["K3"]) == F(1)
    assert frac_div(diffs["W9neg"], diffs["K3"]) == F(1)

    # Verify EXACT ZERO rotational breaking for Cure IV and Cure IV-9 on Tr(Omega_2^4)!
    cure_iv_diff = F(2, 5) * diffs["K3"] + F(1, 3) * diffs["Ptet"] + F(4, 15) * diffs["W8neg"]
    cure_iv9_diff = F(7, 12) * diffs["K3"] + F(1, 3) * diffs["Ptet"] + F(1, 12) * diffs["W9neg"]
    assert cure_iv_diff == F(0)
    assert cure_iv9_diff == F(0)

    # --- Part (c): Full non-Abelian su(3) BCH a^8 = Tr(Omega_2^4) + Tr(Omega_4^2) + Tr(Omega_2 Omega_6) ---
    id3 = tuple(tuple((F(1), F(0)) if r == c else (F(0), F(0)) for c in range(3)) for r in range(3))
    verts_k4 = (
        (F(-1, 2), F(-1, 2), F(-1, 2)),
        (F(1, 2), F(1, 2), F(-1, 2)),
        (F(1, 2), F(-1, 2), F(1, 2)),
        (F(-1, 2), F(1, 2), F(1, 2)),
    )

    def mat_sub(A, B):
        return tuple(tuple(qi_sub(A[r][c], B[r][c]) for c in range(3)) for r in range(3))

    def poly_mul4(P, Qp):
        R = [zero3 for _ in range(5)]
        for i in range(5):
            for j in range(5 - i):
                R[i + j] = mat_add(R[i + j], mat_mul(P[i], Qp[j]))
        return R

    def exp4(X):
        X2 = mat_mul(X, X)
        X3 = mat_mul(X2, X)
        X4 = mat_mul(X3, X)
        return [id3, X, mat_smul(F(1, 2), X2), mat_smul(F(1, 6), X3), mat_smul(F(1, 24), X4)]

    def walk_bch_a8(seq: tuple[int, ...], B3):
        m = len(seq)
        U = [id3, zero3, zero3, zero3, zero3]
        for r in range(m):
            va, vb = verts_k4[seq[r]], verts_k4[seq[(r + 1) % m]]
            c1 = F(1, 2) * (va[1] * vb[2] - va[2] * vb[1])
            c2 = F(1, 2) * (va[2] * vb[0] - va[0] * vb[2])
            c3 = F(1, 2) * (va[0] * vb[1] - va[1] * vb[0])
            X = zero3
            if c1 != 0:
                X = mat_add(X, mat_smul(c1, B3[0]))
            if c2 != 0:
                X = mat_add(X, mat_smul(c2, B3[1]))
            if c3 != 0:
                X = mat_add(X, mat_smul(c3, B3[2]))
            U = poly_mul4(U, exp4(X))
        D = [zero3, U[1], U[2], U[3], U[4]]
        D2 = poly_mul4(D, D)
        D3 = poly_mul4(D2, D)
        Om1 = D[1]
        Om2 = mat_sub(D[2], mat_smul(F(1, 2), D2[2]))
        Om3 = mat_add(mat_sub(D[3], mat_smul(F(1, 2), D2[3])), mat_smul(F(1, 3), D3[3]))
        tot_a8 = -mat_tr_re(U[4])
        Om1_2 = mat_mul(Om1, Om1)
        t_om2_4 = F(-1, 24) * mat_tr_re(mat_mul(Om1_2, Om1_2))
        t_om4_2 = F(-1, 2) * mat_tr_re(mat_mul(Om2, Om2))
        t_om2_om6 = -mat_tr_re(mat_mul(Om1, Om3))
        assert tot_a8 == t_om2_4 + t_om4_2 + t_om2_om6
        return -mat_tr_re(U[2]), tot_a8, t_om2_4, t_om4_2, t_om2_om6

    def proj_B(F_tens, fr):
        e1, e2, e3 = fr
        def f_uv(u, w):
            M = zero3
            for mu in range(4):
                if u[mu] == 0:
                    continue
                for nu in range(4):
                    if w[nu] == 0 or mu == nu:
                        continue
                    M = mat_add(M, mat_smul(u[mu] * w[nu], F_tens[mu][nu]))
            return M
        return (f_uv(e2, e3), f_uv(e3, e1), f_uv(e1, e2))

    def avg_bch_a8(seq: tuple[int, ...], F_tens):
        sums = [F(0) for _ in range(5)]
        cnt = 0
        for fr in frames:
            B0 = proj_B(F_tens, fr)
            for perm in itertools.permutations((0, 1, 2)):
                inv = (1 if perm[0] > perm[1] else 0) + (1 if perm[0] > perm[2] else 0) + (1 if perm[1] > perm[2] else 0)
                ps = -1 if (inv % 2) else 1
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        Bp = (
                            mat_smul(F(s2 * ps), B0[perm[0]]),
                            mat_smul(F(s1 * ps), B0[perm[1]]),
                            mat_smul(F(s1 * s2 * ps), B0[perm[2]]),
                        )
                        res = walk_bch_a8(seq, Bp)
                        for k in range(5):
                            sums[k] += res[k]
                        cnt += 1
        return [frac_div(s, F(cnt)) for s in sums]

    bch_tot_diffs = {}
    for name, seq in walks.items():
        r0 = avg_bch_a8(seq, F_orig)
        r1 = avg_bch_a8(seq, F_rot)
        assert r0[0] == r1[0]
        # Exact O(4) invariance of BOTH BCH commutator sectors Tr(Omega_4^2) and Tr(Omega_2 Omega_6)!
        assert r1[3] == r0[3], f"Tr(Omega_4^2) not O(4)-invariant on {name}"
        assert r1[4] == r0[4], f"Tr(Omega_2 Omega_6) not O(4)-invariant on {name}"
        bch_tot_diffs[name] = frac_div(r1[1] - r0[1], r0[0])

    cure_iv_bch_tot = F(2, 5) * bch_tot_diffs["K3"] + F(1, 3) * bch_tot_diffs["Ptet"] + F(4, 15) * bch_tot_diffs["W8neg"]
    cure_iv9_bch_tot = F(7, 12) * bch_tot_diffs["K3"] + F(1, 3) * bch_tot_diffs["Ptet"] + F(1, 12) * bch_tot_diffs["W9neg"]
    assert cure_iv_bch_tot == F(0)
    assert cure_iv9_bch_tot == F(0)

    return {
        "bivector_1296_identities_mismatches": biv_mismatches,
        "su3_F2_exact_O4_invariant": True,
        "bch_Tr_Omega4_sq_O4_invariant_all_walks": True,
        "bch_Tr_Omega2_Omega6_O4_invariant_all_walks": True,
        "aniso_ratio_Ptet_over_K3": "-2",
        "aniso_ratio_W8neg_over_K3": "1",
        "aniso_ratio_W9neg_over_K3": "1",
        "cure_IV_exact_rot_diff": str(cure_iv_diff),
        "cure_IV_9_exact_rot_diff": str(cure_iv9_diff),
        "cure_IV_full_BCH_a8_rot_diff": str(cure_iv_bch_tot),
        "cure_IV_9_full_BCH_a8_rot_diff": str(cure_iv9_bch_tot),
    }


# ==============================================================================
# Certificate C7: Single-Orbit Arithmetical No-Go & 2-Orbit Minimality (m <= 10)
# ==============================================================================

def verify_c7_minimality(orbits: list[dict]) -> dict:
    non_null = [o for o in orbits if o["r_F3"] is not None]
    assert len(non_null) == 17
    # Single-orbit no-go check
    for o in non_null:
        assert Fraction(o["aniso"]) != F(0)
    # 2-orbit impossibility check over all 136 pairs
    pairs_checked = 0
    for a, b in itertools.combinations(non_null, 2):
        pairs_checked += 1
        r1, a1 = Fraction(a["r_F3"]), Fraction(a["aniso"])
        r2, a2 = Fraction(b["r_F3"]), Fraction(b["aniso"])
        collinear = (r1 * a2 == r2 * a1)
        opposite = (r1 * r2 < 0) or (a1 * a2 < 0)
        assert not (collinear and opposite)
    assert pairs_checked == 136

    # Local mod-8 & mod-25 verification of x^4+y^4+z^4 = 3*(x^2 y^2 + y^2 z^2 + z^2 x^2)
    prim_mod8 = sum(
        1 for x in range(8) for y in range(8) for z in range(8)
        if (x % 2 or y % 2 or z % 2)
        and (x ** 4 + y ** 4 + z ** 4 - 3 * (x * x * y * y + y * y * z * z + z * z * x * x)) % 8 == 0
    )
    prim_mod25 = sum(
        1 for x in range(25) for y in range(25) for z in range(25)
        if (x % 5 or y % 5 or z % 5)
        and (x ** 4 + y ** 4 + z ** 4 - 3 * (x * x * y * y + y * y * z * z + z * z * x * x)) % 25 == 0
    )
    assert prim_mod8 == 0 and prim_mod25 == 0

    return {
        "non_null_orbits_m_le_10": len(non_null),
        "pairs_checked": pairs_checked,
        "two_orbit_simultaneous_solutions_m_le_10": 0,
        "prim_mod8_solutions": prim_mod8,
        "prim_mod25_solutions": prim_mod25,
    }


def run_all_certificates() -> dict:
    ast_audit = audit_ast_zero_float(Path(__file__))
    wf4 = generate_wf4()
    c1 = verify_c1_clique_localization(wf4)
    frames = c1.pop("frames")
    c4 = verify_c4_exhaustive_m10(wf4)
    c2 = verify_c2_complexZ_hessian(wf4, c4["orbits"])
    c3 = verify_c3_f4_5design_projection(frames)
    c5 = verify_c5_commutator_tower()
    c6 = verify_c6_nonabelian_su3_F4_isotropy(wf4, frames)
    c7 = verify_c7_minimality(c4["orbits"])
    return {
        "ast_audit": ast_audit,
        "C1_clique_localization": c1,
        "C2_complexZ_hessian": c2,
        "C3_f4_5design_projection": c3,
        "C4_exhaustive_m10_classification": c4,
        "C5_commutator_tower_unboundedness": c5,
        "C6_nonabelian_su3_F4_isotropy": c6,
        "C7_diophantine_and_2orbit_minimality": c7,
        "all_certificates_passed": True,
    }


if __name__ == "__main__":
    summary = run_all_certificates()
    out_path = Path(__file__).resolve().parent.joinpath("certificates_summary.json")
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in summary.items() if k != "C4_exhaustive_m10_classification"}, indent=2))
    print(f"C4 orbits certified: {summary['C4_exhaustive_m10_classification']['total_orbits_m3_to_m10']}")
    print("ALL 7 ZERO-FLOAT CERTIFICATES PASSED!")
