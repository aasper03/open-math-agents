import Mathlib

/-!
Helper lemmas for the `Erdos827` `4 + 1` mixed-branch case (`R4.H1.R1.H1`) on `xy = 1`:
1. Exact hyperbola circumradius function `f(y) = y + y⁻¹`, `H(a, b, m) = f(a) + f(b) + f(m) + f(a*b*m)`.
2. `H_sub_eq_mul`: exact factorization of `(H(A,B,m₁) - H(C,D,m₁)) - (H(A,B,m₂) - H(C,D,m₂))`
   showing that `H(A,B,m) - H(C,D,m)` is strictly monotone in `m > 0` whenever `A*B ≠ C*D`.
3. `four_distinct_unique_m`: if `{A, B}` and `{C, D}` are distinct unordered pairs of positive reals,
   then `H(A,B,m) = H(C,D,m)` holds for at most one `m > 0`.
4. `four_plus_one_chord_bounds`: from `0 < s < u < t1 < t2` and shortest chord `±P(u)`:
   `6 < s⁻¹^2`, `4 < (u / s)^2` (hence `2 < u / s`), plus `6 < t1^2`, `3 < (u*t1)^2`,
   `11 < (u*t2)^2`, `11 < (t1*t2)^2`.
-/

namespace Erdos827FourPlusOne

noncomputable def f (y : ℝ) : ℝ := y + y⁻¹

noncomputable def H (a b m : ℝ) : ℝ := f a + f b + f m + f (a * b * m)

/-- Exact difference identity comparing two pairs `(A, B)` and `(C, D)` at two values `m₁, m₂`. -/
lemma H_diff_sub_eq {A B C D m₁ m₂ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (H A B m₁ - H C D m₁) - (H A B m₂ - H C D m₂) =
      (A * B - C * D) * (m₁ - m₂) * (1 + (A * B * C * D * m₁ * m₂)⁻¹) := by
  unfold H f
  have hAne : A ≠ 0 := hA.ne'
  have hBne : B ≠ 0 := hB.ne'
  have hCne : C ≠ 0 := hC.ne'
  have hDne : D ≠ 0 := hD.ne'
  have hm1ne : m₁ ≠ 0 := hm₁.ne'
  have hm2ne : m₂ ≠ 0 := hm₂.ne'
  field_simp
  ring

/-- If two pairs `(A, B)` and `(C, D)` of positive reals satisfy `H(A,B,m) = H(C,D,m)` for
two positive values `m₁, m₂`, then either `m₁ = m₂` or `{A, B} = {C, D}` as unordered pairs. -/
lemma four_distinct_unique_m {A B C D m₁ m₂ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h1 : H A B m₁ = H C D m₁) (h2 : H A B m₂ = H C D m₂) :
    m₁ = m₂ ∨ (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  by_cases hm : m₁ = m₂
  · exact Or.inl hm
  right
  have hdiff : (A * B - C * D) * (m₁ - m₂) * (1 + (A * B * C * D * m₁ * m₂)⁻¹) = 0 := by
    have := H_diff_sub_eq hA hB hC hD hm₁ hm₂
    linarith
  have hpos : 0 < 1 + (A * B * C * D * m₁ * m₂)⁻¹ := by positivity
  have hAB_CD : A * B = C * D := by
    have h12 : (A * B - C * D) * (m₁ - m₂) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right hpos.ne'
    have hPQ : A * B - C * D = 0 :=
      (mul_eq_zero.mp h12).resolve_right (sub_ne_zero.mpr hm)
    linarith
  have hsum_eq : f A + f B = f C + f D := by
    unfold H at h1
    rw [hAB_CD] at h1
    linarith
  have hfac : (A + B - (C + D)) * (1 + (A * B)⁻¹) = 0 := by
    have h1' : f A + f B = (A + B) * (1 + (A * B)⁻¹) := by
      unfold f
      have hAne : A ≠ 0 := hA.ne'
      have hBne : B ≠ 0 := hB.ne'
      field_simp; ring
    have h2' : f C + f D = (C + D) * (1 + (C * D)⁻¹) := by
      unfold f
      have hCne : C ≠ 0 := hC.ne'
      have hDne : D ≠ 0 := hD.ne'
      field_simp; ring
    rw [← hAB_CD] at h2'
    linarith
  have hpos2 : 0 < 1 + (A * B)⁻¹ := by positivity
  have hsum : A + B = C + D := by
    have := (mul_eq_zero.mp hfac).resolve_right hpos2.ne'
    linarith
  have hquad : (A - C) * (A - D) = 0 := by nlinarith
  rcases mul_eq_zero.mp hquad with hAC | hAD
  · left; exact ⟨by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩

/-- Corollary: `H(A,B,m) = H(C,D,m)` has a unique positive solution `m` when `{A,B} ≠ {C,D}`. -/
lemma four_distinct_unique_m_of_ne {A B C D m₁ m₂ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : ¬((A = C ∧ B = D) ∨ (A = D ∧ B = C)))
    (h1 : H A B m₁ = H C D m₁) (h2 : H A B m₂ = H C D m₂) :
    m₁ = m₂ :=
  (four_distinct_unique_m hA hB hC hD hm₁ hm₂ h1 h2).resolve_right hne

/-- Unconditional sign determination across a collision `H(A,B,m) = H(C,D,m)`. -/
lemma H_crossing_sign {A B C D m m' : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hm : 0 < m) (hm' : 0 < m')
    (heq : H A B m = H C D m) (hPQ : C * D < A * B) (hmm' : m < m') :
    H C D m' < H A B m' := by
  have hd := H_diff_sub_eq hA hB hC hD hm' hm
  have hpos : 0 < (A * B - C * D) * (m' - m) * (1 + (A * B * C * D * m' * m)⁻¹) := by
    have h1 : 0 < A * B - C * D := sub_pos.mpr hPQ
    have h2 : 0 < m' - m := sub_pos.mpr hmm'
    have h3 : 0 < 1 + (A * B * C * D * m' * m)⁻¹ := by positivity
    exact mul_pos (mul_pos h1 h2) h3
  linarith

/-- Shortest-chord bounds on the negative side (`0 < s < u`, with `d²(P(-s), P(-u)) ≥ d²(P(u), P(-u))`). -/
lemma neg_side_chord_bounds {s u : ℝ}
    (hs : 0 < s) (hsu : s < u)
    (hds : 4 * (u^2 + u⁻¹^2) ≤ (u - s)^2 + (s⁻¹ - u⁻¹)^2) :
    6 < s⁻¹^2 ∧ 4 < (u / s)^2 ∧ 2 < u / s := by
  have hu : 0 < u := hs.trans hsu
  have hinv_lt : u⁻¹ < s⁻¹ := inv_strictAnti₀ hs hsu
  have hinv_u_pos : 0 < u⁻¹ := inv_pos.mpr hu
  have hlt : (u - s)^2 + (s⁻¹ - u⁻¹)^2 < u^2 + s⁻¹^2 := by nlinarith
  have hlow : 3 * u^2 + 4 * u⁻¹^2 < s⁻¹^2 := by linarith
  have hprod : u^2 * u⁻¹^2 = 1 := by field_simp
  have hsinv_6 : 6 < s⁻¹^2 := by
    have hsq : 0 ≤ (Real.sqrt 3 * u - 2 * u⁻¹)^2 := sq_nonneg _
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2s : 4 * Real.sqrt 3 * 1 ≤ 3 * u^2 + 4 * u⁻¹^2 := by
      have : 0 ≤ (Real.sqrt 3 * u - 2 * u⁻¹)^2 := hsq
      have : Real.sqrt 3 * u * (2 * u⁻¹) = 2 * Real.sqrt 3 := by field_simp
      nlinarith
    have h43 : 6 < 4 * Real.sqrt 3 := by
      have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      nlinarith
    linarith
  have hrat_sq : 4 < (u / s)^2 := by
    have hm := mul_lt_mul_of_pos_left hlow (sq_pos_of_pos hu)
    have he1 : u^2 * (3 * u^2 + 4 * u⁻¹^2) = 3 * u^4 + 4 := by field_simp
    have he2 : u^2 * s⁻¹^2 = (u / s)^2 := by field_simp
    nlinarith [sq_pos_of_pos hu]
  have hrat : 2 < u / s := by
    have hnn : 0 < u / s := div_pos hu hs
    nlinarith
  exact ⟨hsinv_6, hrat_sq, hrat⟩

/-- Combined shortest-chord bounds for `4 + 1` with `0 < s < u < t1 < t2`. -/
lemma four_plus_one_chord_bounds {s u t1 t2 : ℝ}
    (hs : 0 < s) (hsu : s < u) (hut1 : u < t1) (ht12 : t1 < t2)
    (hds : 4 * (u^2 + u⁻¹^2) ≤ (u - s)^2 + (s⁻¹ - u⁻¹)^2)
    (hd1 : 4 * (u^2 + u⁻¹^2) ≤ (t1 - u)^2 + (t1⁻¹ - u⁻¹)^2)
    (hd2 : 4 * (u^2 + u⁻¹^2) ≤ (t2 - t1)^2 + (t2⁻¹ - t1⁻¹)^2) :
    6 < s⁻¹^2 ∧ 2 < u / s ∧
      6 < t1^2 ∧ 3 < (u * t1)^2 ∧ 11 < (u * t2)^2 ∧ 11 < (t1 * t2)^2 := by
  obtain ⟨hs6, _, hrat⟩ := neg_side_chord_bounds hs hsu hds
  have hu : 0 < u := hs.trans hsu
  have ht1 : 0 < t1 := hu.trans hut1
  have ht2 : 0 < t2 := ht1.trans ht12
  have hinv1 : t1⁻¹ < u⁻¹ := inv_strictAnti₀ hu hut1
  have hinv1_pos : 0 < t1⁻¹ := inv_pos.mpr ht1
  have hinvu_pos : 0 < u⁻¹ := inv_pos.mpr hu
  have hlt1 : (t1 - u)^2 + (t1⁻¹ - u⁻¹)^2 < t1^2 + u⁻¹^2 := by nlinarith
  have ht1_lower : 4 * u^2 + 3 * u⁻¹^2 < t1^2 := by linarith
  have hprod0 : u^2 * u⁻¹^2 = 1 := by field_simp
  have ht1_6 : 6 < t1^2 := by
    nlinarith [sq_nonneg (2 * u - Real.sqrt 3 * u⁻¹), Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
      sq_nonneg (4 * u^2 - 3 * u⁻¹^2)]
  have hut1_3 : 3 < (u * t1)^2 := by
    have : 4 * u^4 + 3 < (u * t1)^2 := by
      have hm := mul_lt_mul_of_pos_left ht1_lower (sq_pos_of_pos hu)
      have he : u^2 * (4 * u^2 + 3 * u⁻¹^2) = 4 * u^4 + 3 := by field_simp
      linarith
    nlinarith [sq_pos_of_pos hu]
  have hgap_sq : (t2 - t1)^2 * (1 + (t1 * t2)⁻¹^2) = (t2 - t1)^2 + (t2⁻¹ - t1⁻¹)^2 := by
    field_simp; ring
  have hinv12 : (t1 * t2)⁻¹^2 < (1 : ℝ) / 36 := by
    have h36 : 36 < (t1 * t2)^2 := by
      have hsq1 : t1^2 < t2^2 := by nlinarith
      nlinarith
    rw [inv_pow, one_div]
    exact inv_strictAnti₀ (by norm_num) h36
  have hgap_lo : 4 * (u^2 + u⁻¹^2) < (t2 - t1)^2 * (37 / 36) := by
    have hpos_d : 0 < (t2 - t1)^2 := sq_pos_of_pos (sub_pos.mpr ht12)
    have hmul : (t2 - t1)^2 * (1 + (t1 * t2)⁻¹^2) < (t2 - t1)^2 * (37 / 36) :=
      mul_lt_mul_of_pos_left (by linarith only [hinv12]) hpos_d
    linarith only [hd2, hgap_sq, hmul]
  have hu_gap : 144 / 37 < (u * (t2 - t1))^2 := by
    have hm := mul_lt_mul_of_pos_left hgap_lo (sq_pos_of_pos hu)
    have he : u^2 * (4 * (u^2 + u⁻¹^2)) = 4 * u^4 + 4 := by field_simp
    have hmul : u^2 * ((t2 - t1)^2 * (37 / 36)) = (u * (t2 - t1))^2 * (37 / 36) := by ring
    have h4 : 4 < (u * (t2 - t1))^2 * (37 / 36) := by
      have hu4 : 0 < u^4 := by positivity
      linarith only [hm, he, hmul, hu4]
    linarith only [h4]
  have hut2_11 : 11 < (u * t2)^2 := by
    have h1 : Real.sqrt 3 < u * t1 := by
      rw [Real.sqrt_lt' (by positivity)]; exact hut1_3
    have h2 : Real.sqrt (144 / 37) < u * (t2 - t1) := by
      rw [Real.sqrt_lt' (by positivity)]; exact hu_gap
    have hsum : Real.sqrt 3 + Real.sqrt (144 / 37) < u * t2 := by linarith
    have hsq11 : 11 < (Real.sqrt 3 + Real.sqrt (144 / 37))^2 := by
      have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have s144 : Real.sqrt (144 / 37) ^ 2 = 144 / 37 := Real.sq_sqrt (by norm_num)
      have hprod_sq : (2 * (Real.sqrt 3 * Real.sqrt (144 / 37))) ^ 2 = 4 * 3 * (144 / 37) := by
        calc (2 * (Real.sqrt 3 * Real.sqrt (144 / 37))) ^ 2
            = 4 * (Real.sqrt 3 ^ 2) * (Real.sqrt (144 / 37) ^ 2) := by ring
          _ = 4 * 3 * (144 / 37) := by rw [s3, s144]
      have hcross : 5 < 2 * (Real.sqrt 3 * Real.sqrt (144 / 37)) := by
        have hnn : 0 ≤ 2 * (Real.sqrt 3 * Real.sqrt (144 / 37)) := by positivity
        nlinarith only [hprod_sq, hnn]
      linarith only [show (Real.sqrt 3 + Real.sqrt (144 / 37))^2 =
          Real.sqrt 3 ^ 2 + Real.sqrt (144 / 37) ^ 2 + 2 * (Real.sqrt 3 * Real.sqrt (144 / 37)) by ring,
        s3, s144, hcross]
    have hsq_pos : 0 < Real.sqrt 3 + Real.sqrt (144 / 37) := by positivity
    exact hsq11.trans (by nlinarith only [hsum, hsq_pos])
  have ht12_11 : 11 < (t1 * t2)^2 := by
    have : u * t2 < t1 * t2 := mul_lt_mul_of_pos_right hut1 ht2
    nlinarith [mul_pos hu ht2]
  exact ⟨hs6, hrat, ht1_6, hut1_3, hut2_11, ht12_11⟩

#check @four_distinct_unique_m
#check @four_distinct_unique_m_of_ne
#check @H_crossing_sign
#check @neg_side_chord_bounds
#check @four_plus_one_chord_bounds

end Erdos827FourPlusOne
