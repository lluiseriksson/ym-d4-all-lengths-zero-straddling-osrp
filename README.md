# Exact All-Lengths Classification of Zero-Straddling Reflection-Positive 4D $D_4$ Lattice Yang–Mills Actions

Complete machine-verified formalization and zero-float algebraic verification suite accompanying:

> **Exact All-Lengths Classification of Zero-Straddling Reflection-Positive 4D $D_4$ Lattice Yang–Mills Actions: $K_4$-Clique Localization, Quaternionic Magnus $\operatorname{Tr}(F^3)$ Formula, Arithmetical $O(a^4 F^4)$ No-Go, and Simultaneous $O(a^2)$–$O(a^4 F^4)$ Improvement at Minimal Length $m=8$**

## Main Results (7 Exact Structural Theorems, All $SU(N)$ with $N \ge 2$)
1. **All-Lengths $K_4$-Clique Localization ($\forall m \ge 3$):** A closed walk $W$ on 4D $D_4$ satisfies $\max_{g \in W(F_4)} \operatorname{span}_{x_0}(gW) \le 1$ iff $V(W)$ is a clique in the $D_4$ root graph ($\omega(D_4) = 4$, $96$ $K_4$'s at the origin fusing into one $W(F_4)$-orbit via Hadamard reflection $H_4$; unique non-backtracking length gap at $m=5$).
2. **Universal Complex-$Z$ Hessian Proportionality & $r_{\mathrm{EOM}} = -\frac{1}{9}$ Rigidity:** By $S_4$ Schur's Lemma on $Z_1(K_4; \mathbb{R}) \cong \mathbf{3}_{S_4}$, $\overline{H}_W(k) = \frac{4}{3}\|\mathbf{b}(W)\|^2 \frac{|W(F_4)\cdot W|}{32} \overline{H}_{K_3}(k)$ identically for all $k \in \mathbb{C}^4$ and all $m \ge 3$.
3. **12-Frame $F_4$ 5-Design Projection & Exact 3D Quaternionic Magnus Formula:** Via an unconditional $4^6 = 4{,}096$-entry antisymmetrized $6$-tensor identity, $r_{F^3}(W) = \frac{1}{2}(s_6(W)/s_4(W) + \frac{1}{3})$ for every non-null $W \subset K_4$ ($m \ge 3$) and every $SU(N)$, with all-$p$ power scale-invariance $r_{F^3}(W^p) = r_{F^3}(W)$.
4. **Exhaustive $m \le 10$ Classification (`18` $W(F_4)$-orbits):** Sharp $r_{F^3} \ge 0$ barrier through $m \le 7$; overturned at exact minimal length $m = 8$ by $W_{8,\mathrm{neg}} = (e_{01}\Delta_{123}e_{01}^{-1})\Delta_{023}$ ($r_{F^3} = -1/8$); $W_{9,\mathrm{neg}}$ ($r_{F^3} = -7/12$); unique minimal abelianly null commutator walk $W_{10,\mathrm{null}}$ at $m = 10$ (vanishing through $O(a^6)$, leading $O(a^8) = 5/192$).
5. **Commutator-Tower Unboundedness ($\forall k \ge 0$):** Non-backtracking $W_k^\mp = \Delta \cdot (W_{10}^\pm)^k$ ($m = 3 + 10k$) at fixed $F^2$ normalization satisfy $r_{F^3}(W_k^\mp) = \frac{1 \mp 8k}{12} \to \mp\infty$.
6. **Arithmetical Single-Orbit $O(a^4 F^4)$ Rotational-Isotropy No-Go ($\forall m \ge 3$):** $\alpha_{\mathrm{aniso}}(W) = (3\|\mathbf{b}\|^4 - 5\sum b_i^4)/\|\mathbf{b}\|^2 \ne 0$ for every non-null walk via both mod-$8$ ($2$-adic) and mod-$25$ ($5$-adic) descent on $x^4+y^4+z^4 = 3(x^2y^2+y^2z^2+z^2x^2)$.
7. **Simultaneous Exact Improvement (`Cure IV` & `Cure IV-9`) + 2-Orbit Minimality:** Inside $\{K_3, P_{\mathrm{tet}}, W_{8,\mathrm{neg}}\}$, $(f_{K_3}, f_{P_{\mathrm{tet}}}, f_{W_{8,\mathrm{neg}}}) = (\frac{2}{5}, \frac{1}{3}, \frac{4}{15})$ (and $(\frac{7}{12}, \frac{1}{3}, \frac{1}{12})$ with $W_{9,\mathrm{neg}}$) uniquely achieves strict zero-straddling OS-RP, $r_{F^3} = 0$, and exact all-$SU(N)$ non-Abelian $O(a^4 F^4)$ rotational isotropy; $0/136$ pairs of non-null orbits for $m \le 10$ achieve a $2$-orbit solution.

## Verification Artifacts
- **Lean 4.36.0 (`-DwarningAsError=true`, Init-only, zero Mathlib):** `lean/D4ZeroStraddlingClassification.lean` — `28/28` theorems audited with `0 sorryAx`, `0 Classical.choice`, `0 Lean.ofReduceBool`, `0 warnings`.
- **AST-pure zero-float $\mathbb{Z}/\mathbb{Q}$ Python (`python -W error`):** `python/verify_all_lengths_osrp.py` (`float_literals=0, float_calls=0, ast_div=0`, `7/7` certificates C1–C7).
- **Adversarial test suite:** `pytest -W error tests/test_all_lengths_osrp.py` (`8/8` passed).
- **Typeset paper:** `paper/main.tex` -> `paper/main.pdf`.

## Reproduction
```bash
lean -DwarningAsError=true lean/D4ZeroStraddlingClassification.lean
python3 -W error python/verify_all_lengths_osrp.py
pytest -W error -v tests/test_all_lengths_osrp.py
```
