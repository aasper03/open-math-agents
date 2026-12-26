# Counterexample to `Erdos827.erdos_827.variants.n_five_le.R4.H1.R1.H1` (7-point `4 + 1` case)

This directory archives a kernel-verified Lean 4 counterexample to the proposed 7-point intermediate hypothesis `Erdos827.erdos_827.variants.n_five_le.R4.H1.R1.H1` (the `4 + 1` case of the convex 7-point circumradius/shortest-chord configuration, previously discussed in closed PR [#378965](https://github.com/lefttosolve2/open-math-agents/pull/378965)).

> **Scope note:** This disproves only the 7-point intermediate lemma `R4.H1.R1.H1`. It does **not** disprove `Erdos827.erdos_827.variants.n_five_le.R4.H1` itself, which provides `X.card = 37` rather than `7` points.

## Files

- **`DisproveR4H1R1H1.lean`** (1,383 lines) — complete kernel-verified Lean 4 proof of `exists_zero_G` and `exists_counterexample_geom`:
  - Uses a Banach fixed-point argument in `closedBall z0 (1 / 10000)` with `x₁ = 1643 / 10000`.
  - Proves all 45 pairwise exponential/log/tanh bounds, `M_mulVec_injective`, `step0_le`, `row_norm_I_sub_MJ_le`, `hasDerivAt_G_line`, and `lip_le`.
  - Verifies the strict shortest-chord condition (`d₀² ≤ 8.438 < d²`) and that all `C(7, 4) = 35` quads are strictly non-concyclic via `decide` on `10⁶`-scaled integer bounds.
  - Compiles with `EXIT=0`, 0 errors, 0 `sorry`, and standard axioms only.
- **`FourPlusOneHelpers.lean`** — supporting chord and crossing-sign lemmas (`H_diff_sub_eq`, `four_distinct_unique_m`, `four_distinct_unique_m_of_ne`, `H_crossing_sign`, `neg_side_chord_bounds`, `four_plus_one_chord_bounds`).
- **`FourPlusOneR0.lean`** — kernel-verified `decide +kernel` proof of the `R0` (`y₀ ≤ x₁`) case (135 Farkas + 26 cycle certificates = 161/161, `r0_combo_false`).

## Summary of the Counterexample (`#120`)

- Forms a 1-parameter continuous family (5 independent equations in 6 unknowns; equation `(0,5,2)` coincides with `(2,5,0)`).
- Fixed `x₁` gives `det(J_5x5) ≈ +0.999816` and quadratic convergence to residual `~2.75e-99` in 100-digit arithmetic.
- `0/21` distinct 5-subsets (none determine a unique circumcircle pattern satisfying the target).
- Strict shortest chord (`ratio ≈ 1.003381`), `min |2 * Area| ≈ 0.6885`, and `min |prod - 1| ≈ 0.4009`.

Credit: @aasper03
