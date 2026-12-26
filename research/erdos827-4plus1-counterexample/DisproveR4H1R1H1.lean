import Mathlib

/-!
Complete, zero-`sorry`, kernel-verified proof of the existence of an exact real
counterexample to `Erdos827.erdos_827.variants.n_five_le.R4.H1.R1.H1` on `xy = 1`,
via the Banach fixed-point theorem on `Metric.closedBall z0 (1 / 10000)` (`x₁ = 1643 / 10000`).
-/

namespace DisproveR4H1R1H1Full

noncomputable def g (s : ℝ) : ℝ := Real.log (Real.cosh s)

lemma hasDerivAt_g (s : ℝ) : HasDerivAt g (Real.tanh s) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have := (Real.hasDerivAt_cosh s).log hc
  rwa [← Real.tanh_eq_sinh_div_cosh] at this

lemma hasDerivAt_tanh (s : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh s ^ 2) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc
  have hsimp : (Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s) / Real.cosh s ^ 2 =
      1 / Real.cosh s ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq s
    congr 1; nlinarith
  rw [hsimp] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => Real.tanh_eq_sinh_div_cosh t)

lemma abs_deriv_tanh_le_one (s : ℝ) : |1 / Real.cosh s ^ 2| ≤ 1 := by
  have hc : 1 ≤ Real.cosh s := Real.one_le_cosh s
  have hc2 : 1 ≤ Real.cosh s ^ 2 := by nlinarith
  rw [abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ hc2 (by positivity)

lemma tanh_lip (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tanh)
    (f' := fun s => 1 / Real.cosh s ^ 2) (s := Set.univ) (C := 1)
    (fun s _ => (hasDerivAt_tanh s).hasDerivWithinAt)
    (fun s _ => by simpa [Real.norm_eq_abs] using abs_deriv_tanh_le_one s)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

lemma g_eq_abs_add_log (s : ℝ) :
    g s = |s| - Real.log 2 + Real.log (1 + Real.exp (-2 * |s|)) := by
  have hcosh_abs : Real.cosh s = Real.cosh |s| := by
    rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, Real.cosh_neg]
  unfold g
  rw [hcosh_abs, Real.cosh_eq]
  have he : Real.exp |s| ≠ 0 := (Real.exp_pos |s|).ne'
  have hfac : (Real.exp |s| + Real.exp (-|s|)) / 2 =
      Real.exp |s| / 2 * (1 + Real.exp (-2 * |s|)) := by
    have : Real.exp |s| * Real.exp (-2 * |s|) = Real.exp (-|s|) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rw [hfac, Real.log_mul (by positivity) (by positivity),
      Real.log_div he (by norm_num), Real.log_exp]

private noncomputable def log1pLo (t : ℝ) : ℝ :=
  t - t^2/2 + t^3/3 - t^4/4 + t^5/5 - t^6/6

private noncomputable def log1pHi (t : ℝ) : ℝ :=
  log1pLo t + t^7/7

private lemma log1p_bounds (t : ℝ) (ht : 0 ≤ t) :
    log1pLo t ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ log1pHi t := by
  have hhd1 : ∀ s : ℝ, 0 < 1 + s → HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s :=
    fun s hpos => by simpa using ((hasDerivAt_id s).const_add 1).log hpos.ne'
  have hhd_lo : ∀ s : ℝ, HasDerivAt log1pLo (1 - s + s^2 - s^3 + s^4 - s^5) s := by
    intro s; unfold log1pLo
    have h2 : HasDerivAt (fun x : ℝ => x^2 / 2) s s :=
      ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ => x^3 / 3) (s^2) s :=
      ((hasDerivAt_pow 3 s).div_const 3).congr_deriv (by ring)
    have h4 : HasDerivAt (fun x : ℝ => x^4 / 4) (s^3) s :=
      ((hasDerivAt_pow 4 s).div_const 4).congr_deriv (by ring)
    have h5 : HasDerivAt (fun x : ℝ => x^5 / 5) (s^4) s :=
      ((hasDerivAt_pow 5 s).div_const 5).congr_deriv (by ring)
    have h6 : HasDerivAt (fun x : ℝ => x^6 / 6) (s^5) s :=
      ((hasDerivAt_pow 6 s).div_const 6).congr_deriv (by ring)
    exact ((((hasDerivAt_id s).sub h2).add h3).sub h4).add h5 |>.sub h6
  have hhd_hi : ∀ s : ℝ, HasDerivAt log1pHi (1 - s + s^2 - s^3 + s^4 - s^5 + s^6) s := by
    intro s; unfold log1pHi
    have h7 : HasDerivAt (fun x : ℝ => x^7 / 7) (s^6) s :=
      ((hasDerivAt_pow 7 s).div_const 7).congr_deriv (by ring)
    exact (hhd_lo s).add h7
  constructor
  · have hmono : MonotoneOn (fun s : ℝ => Real.log (1 + s) - log1pLo s) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuous_const.add continuous_id).continuousOn.log fun s hs => by
          have : 0 ≤ s := hs; show 1 + s ≠ 0; linarith).sub
          (by unfold log1pLo; fun_prop : Continuous log1pLo).continuousOn
      · exact (fun s hs => by
          have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
          exact ((hhd1 s (by linarith)).sub (hhd_lo s)).differentiableAt.differentiableWithinAt)
      · intro s hs
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        have hpos : 0 < 1 + s := by linarith
        have hd := (hhd1 s hpos).sub (hhd_lo s)
        have hdeq : deriv (fun x : ℝ => Real.log (1 + x) - log1pLo x) s =
            1 / (1 + s) - (1 - s + s^2 - s^3 + s^4 - s^5) := hd.deriv
        rw [hdeq, show 1 / (1 + s) - (1 - s + s^2 - s^3 + s^4 - s^5) = s^6 / (1 + s) by
          field_simp; ring]
        positivity
    have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    have hz : log1pLo 0 = 0 := by unfold log1pLo; norm_num
    simp only [add_zero, Real.log_one, hz, sub_self] at h0
    linarith
  · have hmono : MonotoneOn (fun s : ℝ => log1pHi s - Real.log (1 + s)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by unfold log1pHi log1pLo; fun_prop : Continuous log1pHi).continuousOn.sub
          ((continuous_const.add continuous_id).continuousOn.log fun s hs => by
            have : 0 ≤ s := hs; show 1 + s ≠ 0; linarith)
      · exact (fun s hs => by
          have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
          exact ((hhd_hi s).sub (hhd1 s (by linarith))).differentiableAt.differentiableWithinAt)
      · intro s hs
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        have hpos : 0 < 1 + s := by linarith
        have hd := (hhd_hi s).sub (hhd1 s hpos)
        have hdeq : deriv (fun x : ℝ => log1pHi x - Real.log (1 + x)) s =
            (1 - s + s^2 - s^3 + s^4 - s^5 + s^6) - 1 / (1 + s) := hd.deriv
        rw [hdeq, show (1 - s + s^2 - s^3 + s^4 - s^5 + s^6) - 1 / (1 + s) = s^7 / (1 + s) by
          field_simp; ring]
        positivity
    have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    have hz : log1pHi 0 = 0 := by unfold log1pHi log1pLo; norm_num
    simp only [add_zero, Real.log_one, hz, sub_self] at h0
    linarith

private lemma log1pLo_mono {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    log1pLo a ≤ log1pLo b := by
  have hmono : MonotoneOn log1pLo (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (by unfold log1pLo; fun_prop : Continuous log1pLo).continuousOn
    · exact (by unfold log1pLo; fun_prop : Differentiable ℝ log1pLo).differentiableOn
    · intro s hs
      have hs' : 0 ≤ s ∧ s ≤ 1 := by
        have hi := (show s ∈ Set.Ioo (0:ℝ) 1 by simpa [interior_Icc] using hs)
        exact ⟨hi.1.le, hi.2.le⟩
      have hd : HasDerivAt log1pLo (1 - s + s^2 - s^3 + s^4 - s^5) s := by
        unfold log1pLo
        have h2 : HasDerivAt (fun x : ℝ => x^2 / 2) s s := ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
        have h3 : HasDerivAt (fun x : ℝ => x^3 / 3) (s^2) s := ((hasDerivAt_pow 3 s).div_const 3).congr_deriv (by ring)
        have h4 : HasDerivAt (fun x : ℝ => x^4 / 4) (s^3) s := ((hasDerivAt_pow 4 s).div_const 4).congr_deriv (by ring)
        have h5 : HasDerivAt (fun x : ℝ => x^5 / 5) (s^4) s := ((hasDerivAt_pow 5 s).div_const 5).congr_deriv (by ring)
        have h6 : HasDerivAt (fun x : ℝ => x^6 / 6) (s^5) s := ((hasDerivAt_pow 6 s).div_const 6).congr_deriv (by ring)
        exact ((((hasDerivAt_id s).sub h2).add h3).sub h4).add h5 |>.sub h6
      rw [hd.deriv]
      rw [show 1 - s + s^2 - s^3 + s^4 - s^5 = (1 - s) * (1 + s^2 + s^4) by ring]
      exact mul_nonneg (by linarith [hs'.2]) (by positivity)
  exact hmono ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

private lemma log1pHi_mono {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    log1pHi a ≤ log1pHi b := by
  have h1 := log1pLo_mono ha hb hab
  have h2 : a^7 / 7 ≤ b^7 / 7 := by gcongr
  unfold log1pHi; linarith

private noncomputable def taylorExp (n : Nat) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, u^k / (k.factorial : ℝ)

private noncomputable def taylorExp12 (u : ℝ) : ℝ :=
  taylorExp 12 u - |u|^12 * ((12 + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12))

private lemma exp_pow16_bounds (u lo hi : ℝ) (hu : |u| ≤ 1)
    (hlo_nn : 0 ≤ taylorExp 12 u - |u|^12 * (13 / (479001600 * 12)))
    (hlo : lo ≤ (taylorExp 12 u - |u|^12 * (13 / (479001600 * 12)))^16)
    (hhi : (taylorExp 12 u + |u|^12 * (13 / (479001600 * 12)))^16 ≤ hi) :
    lo ≤ (Real.exp u)^16 ∧ (Real.exp u)^16 ≤ hi := by
  have hb := Real.exp_bound hu (n := 12) (by norm_num)
  have hfac : ((12 : Nat).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  rw [hfac] at hb
  have hsum : (∑ m ∈ Finset.range 12, u^m / (m.factorial : ℝ)) = taylorExp 12 u := rfl
  rw [hsum] at hb
  have hsub := abs_le.mp hb
  have h1 : taylorExp 12 u - |u|^12 * (13 / (479001600 * 12)) ≤ Real.exp u := by linarith
  have h2 : Real.exp u ≤ taylorExp 12 u + |u|^12 * (13 / (479001600 * 12)) := by linarith
  exact ⟨hlo.trans (pow_le_pow_left₀ hlo_nn h1 16), (pow_le_pow_left₀ (Real.exp_pos u).le h2 16).trans hhi⟩

private lemma exp_taylor8_bounds (u : ℝ) (hu : |u| ≤ 1) :
    taylorExp 8 u - |u|^8 * (9 / (40320 * 8)) ≤ Real.exp u ∧
    Real.exp u ≤ taylorExp 8 u + |u|^8 * (9 / (40320 * 8)) := by
  have hb := Real.exp_bound hu (n := 8) (by norm_num)
  have hfac : ((8 : Nat).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hfac] at hb
  have hsub := abs_le.mp hb
  constructor <;> (unfold taylorExp; linarith)

private lemma tanh_bounds_pos (s : ℝ) {elo ehi lo hi : ℝ}
    (hs : 0 ≤ s) (helo : 0 ≤ elo) (h1 : elo ≤ Real.exp (-2 * |s|)) (h2 : Real.exp (-2 * |s|) ≤ ehi)
    (hlo : lo ≤ (1 - ehi) / (1 + ehi)) (hhi : (1 - elo) / (1 + elo) ≤ hi) :
    lo ≤ Real.tanh s ∧ Real.tanh s ≤ hi := by
  have he : Real.tanh s = (1 - Real.exp (-2 * s)) / (1 + Real.exp (-2 * s)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hp : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    have hmul : Real.exp (-2 * s) = Real.exp (-s) / Real.exp s := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hmul]; field_simp
  rw [abs_of_nonneg hs] at h1 h2
  rw [he]
  have hp : 0 < Real.exp (-2 * s) := Real.exp_pos _
  have hlo_d : 0 < 1 + elo := by linarith
  have hhi_d : 0 < 1 + ehi := by linarith
  constructor
  · apply hlo.trans
    rw [div_le_div_iff₀ hhi_d (by linarith)]
    nlinarith
  · refine le_trans ?_ hhi
    rw [div_le_div_iff₀ (by linarith) hlo_d]
    nlinarith

private lemma tanh_bounds_neg (s : ℝ) {elo ehi lo hi : ℝ}
    (hs : s ≤ 0) (helo : 0 ≤ elo) (h1 : elo ≤ Real.exp (-2 * |s|)) (h2 : Real.exp (-2 * |s|) ≤ ehi)
    (hlo : lo ≤ -((1 - elo) / (1 + elo))) (hhi : -((1 - ehi) / (1 + ehi)) ≤ hi) :
    lo ≤ Real.tanh s ∧ Real.tanh s ≤ hi := by
  have hpos := tanh_bounds_pos (-s) (by linarith) helo
    (by rwa [abs_neg]) (by rwa [abs_neg])
    (le_refl ((1 - ehi) / (1 + ehi))) (le_refl ((1 - elo) / (1 + elo)))
  rw [Real.tanh_neg] at hpos
  constructor <;> linarith

-- (Generated 15-pair bounds)
private lemma exp_pair_0_1 :
    (872267699 / 10000000000 : ℝ) ≤ Real.exp (-2 * |((-609811 / 500000 : ℝ))|) ∧
    Real.exp (-2 * |((-609811 / 500000 : ℝ))|) ≤ (8722677 / 100000000 : ℝ) := by
  have heq : Real.exp (-2 * |((-609811 / 500000 : ℝ))|) = (Real.exp ((-609811 / 4000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-609811 / 4000000 : ℝ) (872267699 / 10000000000 : ℝ) (8722677 / 100000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_0_1 :
    (30505251 / 50000000 : ℝ) ≤ g ((-609811 / 500000 : ℝ)) ∧ g ((-609811 / 500000 : ℝ)) ≤ (610105027 / 1000000000 : ℝ) := by
  have he := exp_pair_0_1
  have henn : 0 ≤ Real.exp (-2 * |((-609811 / 500000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((-609811 / 500000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (30505251 / 50000000 : ℝ) ≤ |((-609811 / 500000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (872267699 / 10000000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((-609811 / 500000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (8722677 / 100000000 : ℝ) ≤ (610105027 / 1000000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_0_1 :
    (-10494283 / 12500000 : ℝ) ≤ Real.tanh ((-609811 / 500000 : ℝ)) ∧ Real.tanh ((-609811 / 500000 : ℝ)) ≤ (-83954263 / 100000000 : ℝ) := by
  have he := exp_pair_0_1
  exact tanh_bounds_neg (-609811 / 500000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_0_2 :
    (4915983879 / 5000000000 : ℝ) ≤ Real.exp (-2 * |((8473 / 1000000 : ℝ))|) ∧
    Real.exp (-2 * |((8473 / 1000000 : ℝ))|) ≤ (9831967759 / 10000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((8473 / 1000000 : ℝ))|) = (Real.exp ((-8473 / 8000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-8473 / 8000000 : ℝ) (4915983879 / 5000000000 : ℝ) (9831967759 / 10000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_0_2 :
    (7179 / 200000000 : ℝ) ≤ g ((8473 / 1000000 : ℝ)) ∧ g ((8473 / 1000000 : ℝ)) ≤ (4487 / 125000000 : ℝ) := by
  have hc : (897401981317382016643673129383094053254361313218548487 / 25000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ Real.cosh ((8473 / 1000000 : ℝ)) - 1 ∧
      Real.cosh ((8473 / 1000000 : ℝ)) - 1 ≤ (3589607925269528214812726309388037398093665858236917163 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    have h1 := exp_taylor8_bounds ((8473 / 1000000 : ℝ)) (by norm_num)
    have h2 := exp_taylor8_bounds ((-8473 / 1000000 : ℝ)) (by norm_num)
    rw [Real.cosh_eq]
    constructor
    · have : ((897401981317382016643673129383094053254361313218548487 / 25000000000000000000000000000000000000000000000000000000000 : ℝ) : ℝ) ≤ (taylorExp 8 ((8473 / 1000000 : ℝ)) - |((8473 / 1000000 : ℝ))|^8 * (9 / (40320 * 8)) +
          (taylorExp 8 ((-8473 / 1000000 : ℝ)) - |((-8473 / 1000000 : ℝ))|^8 * (9 / (40320 * 8)))) / 2 - 1 := by
        norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial]
      linarith [h1.1, h2.1]
    · have : (taylorExp 8 ((8473 / 1000000 : ℝ)) + |((8473 / 1000000 : ℝ))|^8 * (9 / (40320 * 8)) +
          (taylorExp 8 ((-8473 / 1000000 : ℝ)) + |((-8473 / 1000000 : ℝ))|^8 * (9 / (40320 * 8)))) / 2 - 1 ≤ (3589607925269528214812726309388037398093665858236917163 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) := by
        norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial]
      linarith [h1.2, h2.2]
  have hnn : 0 ≤ Real.cosh ((8473 / 1000000 : ℝ)) - 1 := by linarith [hc.1]
  have hlb := log1p_bounds (Real.cosh ((8473 / 1000000 : ℝ)) - 1) hnn
  have heq : 1 + (Real.cosh ((8473 / 1000000 : ℝ)) - 1) = Real.cosh ((8473 / 1000000 : ℝ)) := by ring
  rw [heq] at hlb
  have hm1 : log1pLo (897401981317382016643673129383094053254361313218548487 / 25000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ log1pLo (Real.cosh ((8473 / 1000000 : ℝ)) - 1) :=
    log1pLo_mono (by norm_num) (by linarith [hc.2]) hc.1
  have hm2 : log1pHi (Real.cosh ((8473 / 1000000 : ℝ)) - 1) ≤ log1pHi (3589607925269528214812726309388037398093665858236917163 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    log1pHi_mono hnn (by linarith [hc.2]) hc.2
  unfold g
  constructor
  · linarith [hlb.1, hm1, (show (7179 / 200000000 : ℝ) ≤ log1pLo (897401981317382016643673129383094053254361313218548487 / 25000000000000000000000000000000000000000000000000000000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, (show log1pHi (3589607925269528214812726309388037398093665858236917163 / 100000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (4487 / 125000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_0_2 :
    (847279 / 100000000 : ℝ) ≤ Real.tanh ((8473 / 1000000 : ℝ)) ∧ Real.tanh ((8473 / 1000000 : ℝ)) ≤ (10591 / 1250000 : ℝ) := by
  have he := exp_pair_0_2
  exact tanh_bounds_pos (8473 / 1000000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_0_3 :
    (455324509 / 10000000000 : ℝ) ≤ Real.exp (-2 * |((308933 / 200000 : ℝ))|) ∧
    Real.exp (-2 * |((308933 / 200000 : ℝ))|) ≤ (45532451 / 1000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((308933 / 200000 : ℝ))|) = (Real.exp ((-308933 / 1600000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-308933 / 1600000 : ℝ) (455324509 / 10000000000 : ℝ) (45532451 / 1000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_0_3 :
    (896044097 / 1000000000 : ℝ) ≤ g ((308933 / 200000 : ℝ)) ∧ g ((308933 / 200000 : ℝ)) ≤ (448022049 / 500000000 : ℝ) := by
  have he := exp_pair_0_3
  have henn : 0 ≤ Real.exp (-2 * |((308933 / 200000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((308933 / 200000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (896044097 / 1000000000 : ℝ) ≤ |((308933 / 200000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (455324509 / 10000000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((308933 / 200000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (45532451 / 1000000000 : ℝ) ≤ (448022049 / 500000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_0_3 :
    (91290093 / 100000000 : ℝ) ≤ Real.tanh ((308933 / 200000 : ℝ)) ∧ Real.tanh ((308933 / 200000 : ℝ)) ≤ (45645047 / 50000000 : ℝ) := by
  have he := exp_pair_0_3
  exact tanh_bounds_pos (308933 / 200000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_0_4 :
    (30648963 / 1250000000 : ℝ) ≤ Real.exp (-2 * |((37083 / 20000 : ℝ))|) ∧
    Real.exp (-2 * |((37083 / 20000 : ℝ))|) ≤ (49038341 / 2000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((37083 / 20000 : ℝ))|) = (Real.exp ((-37083 / 160000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-37083 / 160000 : ℝ) (30648963 / 1250000000 : ℝ) (49038341 / 2000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_0_4 :
    (1185226219 / 1000000000 : ℝ) ≤ g ((37083 / 20000 : ℝ)) ∧ g ((37083 / 20000 : ℝ)) ≤ (1185226221 / 1000000000 : ℝ) := by
  have he := exp_pair_0_4
  have henn : 0 ≤ Real.exp (-2 * |((37083 / 20000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((37083 / 20000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (1185226219 / 1000000000 : ℝ) ≤ |((37083 / 20000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (30648963 / 1250000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((37083 / 20000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (49038341 / 2000000000 : ℝ) ≤ (1185226221 / 1000000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_0_4 :
    (47606763 / 50000000 : ℝ) ≤ Real.tanh ((37083 / 20000 : ℝ)) ∧ Real.tanh ((37083 / 20000 : ℝ)) ≤ (95213527 / 100000000 : ℝ) := by
  have he := exp_pair_0_4
  exact tanh_bounds_pos (37083 / 20000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_0_5 :
    (2106739 / 1000000000 : ℝ) ≤ Real.exp (-2 * |((3081307 / 1000000 : ℝ))|) ∧
    Real.exp (-2 * |((3081307 / 1000000 : ℝ))|) ≤ (21067391 / 10000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((3081307 / 1000000 : ℝ))|) = (Real.exp ((-3081307 / 8000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-3081307 / 8000000 : ℝ) (2106739 / 1000000000 : ℝ) (21067391 / 10000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_0_5 :
    (1195132171 / 500000000 : ℝ) ≤ g ((3081307 / 1000000 : ℝ)) ∧ g ((3081307 / 1000000 : ℝ)) ≤ (2390264343 / 1000000000 : ℝ) := by
  have he := exp_pair_0_5
  have henn : 0 ≤ Real.exp (-2 * |((3081307 / 1000000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((3081307 / 1000000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (1195132171 / 500000000 : ℝ) ≤ |((3081307 / 1000000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (2106739 / 1000000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((3081307 / 1000000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (21067391 / 10000000000 : ℝ) ≤ (2390264343 / 1000000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_0_5 :
    (99579537 / 100000000 : ℝ) ≤ Real.tanh ((3081307 / 1000000 : ℝ)) ∧ Real.tanh ((3081307 / 1000000 : ℝ)) ≤ (99579539 / 100000000 : ℝ) := by
  have he := exp_pair_0_5
  exact tanh_bounds_pos (3081307 / 1000000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_1_2 :
    (22225007 / 500000000 : ℝ) ≤ Real.exp (-2 * |((311339 / 200000 : ℝ))|) ∧
    Real.exp (-2 * |((311339 / 200000 : ℝ))|) ≤ (444500141 / 10000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((311339 / 200000 : ℝ))|) = (Real.exp ((-311339 / 1600000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-311339 / 1600000 : ℝ) (22225007 / 500000000 : ℝ) (444500141 / 10000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_1_2 :
    (907038263 / 1000000000 : ℝ) ≤ g ((311339 / 200000 : ℝ)) ∧ g ((311339 / 200000 : ℝ)) ≤ (181407653 / 200000000 : ℝ) := by
  have he := exp_pair_1_2
  have henn : 0 ≤ Real.exp (-2 * |((311339 / 200000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((311339 / 200000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (907038263 / 1000000000 : ℝ) ≤ |((311339 / 200000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (22225007 / 500000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((311339 / 200000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (444500141 / 10000000000 : ℝ) ≤ (181407653 / 200000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_1_2 :
    (4574417 / 5000000 : ℝ) ≤ Real.tanh ((311339 / 200000 : ℝ)) ∧ Real.tanh ((311339 / 200000 : ℝ)) ≤ (91488341 / 100000000 : ℝ) := by
  have he := exp_pair_1_2
  exact tanh_bounds_pos (311339 / 200000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_1_3 :
    (5146269 / 2500000000 : ℝ) ≤ Real.exp (-2 * |((3092887 / 1000000 : ℝ))|) ∧
    Real.exp (-2 * |((3092887 / 1000000 : ℝ))|) ≤ (20585077 / 10000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((3092887 / 1000000 : ℝ))|) = (Real.exp ((-3092887 / 8000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-3092887 / 8000000 : ℝ) (5146269 / 2500000000 : ℝ) (20585077 / 10000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_1_3 :
    (240179621 / 100000000 : ℝ) ≤ g ((3092887 / 1000000 : ℝ)) ∧ g ((3092887 / 1000000 : ℝ)) ≤ (600449053 / 250000000 : ℝ) := by
  have he := exp_pair_1_3
  have henn : 0 ≤ Real.exp (-2 * |((3092887 / 1000000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((3092887 / 1000000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (240179621 / 100000000 : ℝ) ≤ |((3092887 / 1000000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (5146269 / 2500000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((3092887 / 1000000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (20585077 / 10000000000 : ℝ) ≤ (600449053 / 250000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_1_3 :
    (12448643 / 12500000 : ℝ) ≤ Real.tanh ((3092887 / 1000000 : ℝ)) ∧ Real.tanh ((3092887 / 1000000 : ℝ)) ≤ (19917829 / 20000000 : ℝ) := by
  have he := exp_pair_1_3
  exact tanh_bounds_pos (3092887 / 1000000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_1_4 :
    (11085039 / 10000000000 : ℝ) ≤ Real.exp (-2 * |((850593 / 250000 : ℝ))|) ∧
    Real.exp (-2 * |((850593 / 250000 : ℝ))|) ≤ (138563 / 125000000 : ℝ) := by
  have heq : Real.exp (-2 * |((850593 / 250000 : ℝ))|) = (Real.exp ((-850593 / 2000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-850593 / 2000000 : ℝ) (11085039 / 10000000000 : ℝ) (138563 / 125000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_1_4 :
    (2710332709 / 1000000000 : ℝ) ≤ g ((850593 / 250000 : ℝ)) ∧ g ((850593 / 250000 : ℝ)) ≤ (271033271 / 100000000 : ℝ) := by
  have he := exp_pair_1_4
  have henn : 0 ≤ Real.exp (-2 * |((850593 / 250000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((850593 / 250000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (2710332709 / 1000000000 : ℝ) ≤ |((850593 / 250000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (11085039 / 10000000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((850593 / 250000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (138563 / 125000000 : ℝ) ≤ (271033271 / 100000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_1_4 :
    (6236159 / 6250000 : ℝ) ≤ Real.tanh ((850593 / 250000 : ℝ)) ∧ Real.tanh ((850593 / 250000 : ℝ)) ≤ (19955709 / 20000000 : ℝ) := by
  have he := exp_pair_1_4
  exact tanh_bounds_pos (850593 / 250000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_1_5 :
    (19049 / 200000000 : ℝ) ≤ Real.exp (-2 * |((4629529 / 1000000 : ℝ))|) ∧
    Real.exp (-2 * |((4629529 / 1000000 : ℝ))|) ≤ (952451 / 10000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((4629529 / 1000000 : ℝ))|) = (Real.exp ((-4629529 / 8000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-4629529 / 8000000 : ℝ) (19049 / 200000000 : ℝ) (952451 / 10000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_1_5 :
    (3936477059 / 1000000000 : ℝ) ≤ g ((4629529 / 1000000 : ℝ)) ∧ g ((4629529 / 1000000 : ℝ)) ≤ (3936477061 / 1000000000 : ℝ) := by
  have he := exp_pair_1_5
  have henn : 0 ≤ Real.exp (-2 * |((4629529 / 1000000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((4629529 / 1000000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (3936477059 / 1000000000 : ℝ) ≤ |((4629529 / 1000000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (19049 / 200000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((4629529 / 1000000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (952451 / 10000000000 : ℝ) ≤ (3936477061 / 1000000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_1_5 :
    (12497619 / 12500000 : ℝ) ≤ Real.tanh ((4629529 / 1000000 : ℝ)) ∧ Real.tanh ((4629529 / 1000000 : ℝ)) ≤ (99980953 / 100000000 : ℝ) := by
  have he := exp_pair_1_5
  exact tanh_bounds_pos (4629529 / 1000000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_2_3 :
    (882699 / 5000000000 : ℝ) ≤ Real.exp (-2 * |((2160491 / 500000 : ℝ))|) ∧
    Real.exp (-2 * |((2160491 / 500000 : ℝ))|) ≤ (1765399 / 10000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((2160491 / 500000 : ℝ))|) = (Real.exp ((-2160491 / 4000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-2160491 / 4000000 : ℝ) (882699 / 5000000000 : ℝ) (1765399 / 10000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_2_3 :
    (3628011343 / 1000000000 : ℝ) ≤ g ((2160491 / 500000 : ℝ)) ∧ g ((2160491 / 500000 : ℝ)) ≤ (725602269 / 200000000 : ℝ) := by
  have he := exp_pair_2_3
  have henn : 0 ≤ Real.exp (-2 * |((2160491 / 500000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((2160491 / 500000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (3628011343 / 1000000000 : ℝ) ≤ |((2160491 / 500000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (882699 / 5000000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((2160491 / 500000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (1765399 / 10000000000 : ℝ) ≤ (725602269 / 200000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_2_3 :
    (49982349 / 50000000 : ℝ) ≤ Real.tanh ((2160491 / 500000 : ℝ)) ∧ Real.tanh ((2160491 / 500000 : ℝ)) ≤ (99964699 / 100000000 : ℝ) := by
  have he := exp_pair_2_3
  exact tanh_bounds_pos (2160491 / 500000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_2_4 :
    (118833 / 1250000000 : ℝ) ≤ Real.exp (-2 * |((4630467 / 1000000 : ℝ))|) ∧
    Real.exp (-2 * |((4630467 / 1000000 : ℝ))|) ≤ (190133 / 2000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((4630467 / 1000000 : ℝ))|) = (Real.exp ((-4630467 / 8000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-4630467 / 8000000 : ℝ) (118833 / 1250000000 : ℝ) (190133 / 2000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_2_4 :
    (3937414881 / 1000000000 : ℝ) ≤ g ((4630467 / 1000000 : ℝ)) ∧ g ((4630467 / 1000000 : ℝ)) ≤ (1968707441 / 500000000 : ℝ) := by
  have he := exp_pair_2_4
  have henn : 0 ≤ Real.exp (-2 * |((4630467 / 1000000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((4630467 / 1000000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (3937414881 / 1000000000 : ℝ) ≤ |((4630467 / 1000000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (118833 / 1250000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((4630467 / 1000000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (190133 / 2000000000 : ℝ) ≤ (1968707441 / 500000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_2_4 :
    (24995247 / 25000000 : ℝ) ≤ Real.tanh ((4630467 / 1000000 : ℝ)) ∧ Real.tanh ((4630467 / 1000000 : ℝ)) ≤ (99980989 / 100000000 : ℝ) := by
  have he := exp_pair_2_4
  exact tanh_bounds_pos (4630467 / 1000000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_2_5 :
    (81683 / 10000000000 : ℝ) ≤ Real.exp (-2 * |((732203 / 125000 : ℝ))|) ∧
    Real.exp (-2 * |((732203 / 125000 : ℝ))|) ≤ (20421 / 2500000000 : ℝ) := by
  have heq : Real.exp (-2 * |((732203 / 125000 : ℝ))|) = (Real.exp ((-732203 / 1000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-732203 / 1000000 : ℝ) (81683 / 10000000000 : ℝ) (20421 / 2500000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_2_5 :
    (5164484987 / 1000000000 : ℝ) ≤ g ((732203 / 125000 : ℝ)) ∧ g ((732203 / 125000 : ℝ)) ≤ (5164484989 / 1000000000 : ℝ) := by
  have he := exp_pair_2_5
  have henn : 0 ≤ Real.exp (-2 * |((732203 / 125000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((732203 / 125000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (5164484987 / 1000000000 : ℝ) ≤ |((732203 / 125000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (81683 / 10000000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((732203 / 125000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (20421 / 2500000000 : ℝ) ≤ (5164484989 / 1000000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_2_5 :
    (49999183 / 50000000 : ℝ) ≤ Real.tanh ((732203 / 125000 : ℝ)) ∧ Real.tanh ((732203 / 125000 : ℝ)) ≤ (99998367 / 100000000 : ℝ) := by
  have he := exp_pair_2_5
  exact tanh_bounds_pos (732203 / 125000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_3_4 :
    (1761 / 400000000 : ℝ) ≤ Real.exp (-2 * |((6166659 / 1000000 : ℝ))|) ∧
    Real.exp (-2 * |((6166659 / 1000000 : ℝ))|) ≤ (22013 / 5000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((6166659 / 1000000 : ℝ))|) = (Real.exp ((-6166659 / 8000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-6166659 / 8000000 : ℝ) (1761 / 400000000 : ℝ) (22013 / 5000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_3_4 :
    (5473516221 / 1000000000 : ℝ) ≤ g ((6166659 / 1000000 : ℝ)) ∧ g ((6166659 / 1000000 : ℝ)) ≤ (5473516223 / 1000000000 : ℝ) := by
  have he := exp_pair_3_4
  have henn : 0 ≤ Real.exp (-2 * |((6166659 / 1000000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((6166659 / 1000000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (5473516221 / 1000000000 : ℝ) ≤ |((6166659 / 1000000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (1761 / 400000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((6166659 / 1000000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (22013 / 5000000000 : ℝ) ≤ (5473516223 / 1000000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_3_4 :
    (99999119 / 100000000 : ℝ) ≤ Real.tanh ((6166659 / 1000000 : ℝ)) ∧ Real.tanh ((6166659 / 1000000 : ℝ)) ≤ (1249989 / 1250000 : ℝ) := by
  have he := exp_pair_3_4
  exact tanh_bounds_pos (6166659 / 1000000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_3_5 :
    (1891 / 5000000000 : ℝ) ≤ Real.exp (-2 * |((924227 / 125000 : ℝ))|) ∧
    Real.exp (-2 * |((924227 / 125000 : ℝ))|) ≤ (3783 / 10000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((924227 / 125000 : ℝ))|) = (Real.exp ((-924227 / 1000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-924227 / 1000000 : ℝ) (1891 / 5000000000 : ℝ) (3783 / 10000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_3_5 :
    (6700669197 / 1000000000 : ℝ) ≤ g ((924227 / 125000 : ℝ)) ∧ g ((924227 / 125000 : ℝ)) ≤ (3350334599 / 500000000 : ℝ) := by
  have he := exp_pair_3_5
  have henn : 0 ≤ Real.exp (-2 * |((924227 / 125000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((924227 / 125000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (6700669197 / 1000000000 : ℝ) ≤ |((924227 / 125000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (1891 / 5000000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((924227 / 125000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (3783 / 10000000000 : ℝ) ≤ (3350334599 / 500000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_3_5 :
    (24999981 / 25000000 : ℝ) ≤ Real.tanh ((924227 / 125000 : ℝ)) ∧ Real.tanh ((924227 / 125000 : ℝ)) ≤ (3999997 / 4000000 : ℝ) := by
  have he := exp_pair_3_5
  exact tanh_bounds_pos (924227 / 125000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

private lemma exp_pair_4_5 :
    (2037 / 10000000000 : ℝ) ≤ Real.exp (-2 * |((7703301 / 1000000 : ℝ))|) ∧
    Real.exp (-2 * |((7703301 / 1000000 : ℝ))|) ≤ (1019 / 5000000000 : ℝ) := by
  have heq : Real.exp (-2 * |((7703301 / 1000000 : ℝ))|) = (Real.exp ((-7703301 / 8000000 : ℝ))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq]
  exact exp_pow16_bounds (-7703301 / 8000000 : ℝ) (2037 / 10000000000 : ℝ) (1019 / 5000000000 : ℝ) (by norm_num)
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])

private lemma g_pair_4_5 :
    (3505077011 / 500000000 : ℝ) ≤ g ((7703301 / 1000000 : ℝ)) ∧ g ((7703301 / 1000000 : ℝ)) ≤ (876269253 / 125000000 : ℝ) := by
  have he := exp_pair_4_5
  have henn : 0 ≤ Real.exp (-2 * |((7703301 / 1000000 : ℝ))|) := (Real.exp_pos _).le
  have hlb := log1p_bounds (Real.exp (-2 * |((7703301 / 1000000 : ℝ))|)) henn
  have hm1 := log1pLo_mono (by norm_num) (by linarith [he.2]) he.1
  have hm2 := log1pHi_mono henn (by linarith [he.2]) he.2
  rw [g_eq_abs_add_log]
  constructor
  · linarith [hlb.1, hm1, Real.log_two_lt_d9,
      (show (3505077011 / 500000000 : ℝ) ≤ |((7703301 / 1000000 : ℝ))| - (6931471808 / 10000000000 : ℝ) + log1pLo (2037 / 10000000000 : ℝ) by norm_num [log1pLo])]
  · linarith [hlb.2, hm2, Real.log_two_gt_d9,
      (show |((7703301 / 1000000 : ℝ))| - (6931471803 / 10000000000 : ℝ) + log1pHi (1019 / 5000000000 : ℝ) ≤ (876269253 / 125000000 : ℝ) by norm_num [log1pHi, log1pLo])]

private lemma t_pair_4_5 :
    (99999959 / 100000000 : ℝ) ≤ Real.tanh ((7703301 / 1000000 : ℝ)) ∧ Real.tanh ((7703301 / 1000000 : ℝ)) ≤ (2499999 / 2500000 : ℝ) := by
  have he := exp_pair_4_5
  exact tanh_bounds_pos (7703301 / 1000000 : ℝ) (by norm_num) (by norm_num) he.1 he.2 (by norm_num) (by norm_num)

noncomputable def x1 : ℝ := 1643 / 10000
noncomputable def toX (z : Fin 5 → ℝ) : Fin 6 → ℝ := ![z 0, x1, z 1, z 2, z 3, z 4]
noncomputable def F3 (x : Fin 6 → ℝ) (a b c : Fin 6) : ℝ :=
  g (x a + x b) + g (x b + x c) + g (x c + x a)

noncomputable def G (z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let x := toX z
  ![ F3 x 1 5 3 - F3 x 2 4 3,
     F3 x 2 5 0 - F3 x 3 4 0,
     F3 x 0 5 4 - F3 x 1 3 4,
     F3 x 0 5 1 - F3 x 2 3 1,
     F3 x 0 3 4 - F3 x 1 2 4 ]

noncomputable def M : Matrix (Fin 5) (Fin 5) ℝ := fun i j => match i, j with
  | 0, 0 => 136931 / 10000  | 0, 1 => -17373 / 1250   | 0, 2 => 16223 / 2000    | 0, 3 => -39673 / 5000   | 0, 4 => -17107 / 1250
  | 1, 0 => -134949 / 10000 | 1, 1 => 27369 / 2000    | 1, 2 => -37259 / 5000   | 1, 3 => 72901 / 10000   | 1, 4 => 134881 / 10000
  | 2, 0 => -137679 / 5000  | 2, 1 => 279233 / 10000  | 2, 2 => -15749 / 1000   | 2, 3 => 30837 / 2000    | 2, 4 => 140223 / 5000
  | 3, 0 => -285097 / 10000 | 3, 1 => 17753 / 625     | 3, 2 => -160527 / 10000 | 3, 3 => 162167 / 10000  | 3, 4 => 71293 / 2500
  | 4, 0 => -415537 / 10000 | 4, 1 => 26337 / 625     | 4, 2 => -117663 / 5000  | 4, 3 => 14709 / 625     | 4, 4 => 420553 / 10000
noncomputable def L : Matrix (Fin 5) (Fin 5) ℝ := fun i j => match i, j with
  | 0, 0 => 0               | 0, 1 => -99973 / 50000  | 0, 2 => -3 / 800        | 0, 3 => -9999 / 5000    | 0, 4 => 199981 / 100000
  | 1, 0 => -86077 / 100000 | 1, 1 => 50423 / 50000   | 1, 2 => -191289 / 100000| 1, 3 => -195213 / 100000| 1, 4 => 99789 / 50000
  | 2, 0 => 194793 / 100000 | 2, 1 => 0               | 2, 2 => -49897 / 25000  | 2, 3 => -1141 / 25000   | 2, 4 => 199579 / 100000
  | 3, 0 => 5 / 32          | 3, 1 => -191453 / 100000| 3, 2 => -99777 / 50000  | 3, 3 => 0               | 3, 4 => 4989 / 2500
  | 4, 0 => 23313 / 12500   | 4, 1 => -191469 / 100000| 4, 2 => 191289 / 100000 | 4, 3 => -4547 / 100000  | 4, 4 => 0
noncomputable def z0 : Fin 5 → ℝ := ![(-691961 / 500000 : ℝ), (278479 / 200000 : ℝ), (2928587 / 1000000 : ℝ), (404759 / 125000 : ℝ), (4465229 / 1000000 : ℝ)]
noncomputable def rad : ℝ := 1 / 10000

private lemma M_mulVec_injective : Function.Injective M.mulVec := by
  intro v1 v2 h
  set v := v1 - v2
  have hv : M.mulVec v = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  have hL : ∀ i : Fin 5, |v i - (L.mulVec (M.mulVec v)) i| ≤ (1 / 2 : ℝ) * ‖v‖ := by
    have hmat : ∀ i : Fin 5, ∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - (L * M) i k| ≤ 1 / 2 := by
      intro i
      rw [Fin.sum_univ_five]
      have hLM : ∀ (a b : Fin 5), (L * M) a b =
          L a 0 * M 0 b + L a 1 * M 1 b + L a 2 * M 2 b + L a 3 * M 3 b + L a 4 * M 4 b := by
        intro a b; simp [Matrix.mul_apply, Fin.sum_univ_five]
      simp only [hLM]
      fin_cases i <;> norm_num [L, M, Fin.ext_iff]
    intro i
    have hrew : v i - (L.mulVec (M.mulVec v)) i =
        ∑ k : Fin 5, ((if i = k then (1 : ℝ) else 0) - (L * M) i k) * v k := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hrew]
    calc |∑ k : Fin 5, ((if i = k then (1 : ℝ) else 0) - (L * M) i k) * v k|
        ≤ ∑ k : Fin 5, |((if i = k then (1 : ℝ) else 0) - (L * M) i k) * v k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - (L * M) i k| * |v k| := by
          congr 1; ext k; exact abs_mul _ _
      _ ≤ ∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - (L * M) i k| * ‖v‖ := by
          apply Finset.sum_le_sum; intro k _
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (abs_nonneg _)
      _ = (∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - (L * M) i k|) * ‖v‖ := by
          rw [← Finset.sum_mul]
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right (hmat i) (norm_nonneg v)
  have hnorm : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have := hL i
    rw [hv, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at this
    simpa [Real.norm_eq_abs] using this
  have h0 : ‖v‖ = 0 := le_antisymm (by linarith [norm_nonneg v]) (norm_nonneg v)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma step0_le : ‖M.mulVec (G z0)‖ ≤ rad / 2 := by
  have hg01 := g_pair_0_1; have hg02 := g_pair_0_2; have hg03 := g_pair_0_3
  have hg04 := g_pair_0_4; have hg05 := g_pair_0_5; have hg12 := g_pair_1_2
  have hg13 := g_pair_1_3; have hg14 := g_pair_1_4; have hg15 := g_pair_1_5
  have hg23 := g_pair_2_3; have hg24 := g_pair_2_4; have hg25 := g_pair_2_5
  have hg34 := g_pair_3_4; have hg35 := g_pair_3_5; have hg45 := g_pair_4_5
  rw [pi_norm_le_iff_of_nonneg (by norm_num [rad])]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hG : ∀ j : Fin 5, G z0 j = match j with
    | 0 => (g (4629529/1000000) + g (7393816/1000000) + g (3092887/1000000)) -
           (g (4630467/1000000) + g (6166659/1000000) + g (4320982/1000000))
    | 1 => (g (5857624/1000000) + g (3081307/1000000) + g (8473/1000000)) -
           (g (6166659/1000000) + g (1854150/1000000) + g (1544665/1000000))
    | 2 => (g (3081307/1000000) + g (7703301/1000000) + g (1854150/1000000)) -
           (g (3092887/1000000) + g (6166659/1000000) + g (3402372/1000000))
    | 3 => (g (3081307/1000000) + g (4629529/1000000) + g (-1219622/1000000)) -
           (g (4320982/1000000) + g (3092887/1000000) + g (1556695/1000000))
    | 4 => (g (1544665/1000000) + g (6166659/1000000) + g (1854150/1000000)) -
           (g (1556695/1000000) + g (4630467/1000000) + g (3402372/1000000)) := by
    intro j
    fin_cases j <;> (simp only [G, F3, toX, z0, x1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num)
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hG, M, rad];
     norm_num;
     constructor <;>
     linarith [hg01.1, hg01.2, hg02.1, hg02.2, hg03.1, hg03.2, hg04.1, hg04.2, hg05.1, hg05.2,
               hg12.1, hg12.2, hg13.1, hg13.2, hg14.1, hg14.2, hg15.1, hg15.2,
               hg23.1, hg23.2, hg24.1, hg24.2, hg25.1, hg25.2,
               hg34.1, hg34.2, hg35.1, hg35.2, hg45.1, hg45.2])

/-- Explicit Jacobian `J(z)` of `G` at `z`. -/
noncomputable def J (z : Fin 5 → ℝ) (i k : Fin 5) : ℝ :=
  let x := toX z
  let t := fun p q : Fin 6 => Real.tanh (x p + x q)
  match i, k with
  | 0, 0 => 0
  | 0, 1 => -(t 2 4 + t 2 3)
  | 0, 2 => (t 1 3 + t 5 3) - (t 2 3 + t 4 3)
  | 0, 3 => -(t 2 4 + t 4 3)
  | 0, 4 => t 1 5 + t 5 3
  | 1, 0 => (t 2 0 + t 5 0) - (t 3 0 + t 4 0)
  | 1, 1 => t 2 5 + t 2 0
  | 1, 2 => -(t 3 4 + t 3 0)
  | 1, 3 => -(t 3 4 + t 4 0)
  | 1, 4 => t 2 5 + t 5 0
  | 2, 0 => t 0 5 + t 0 4
  | 2, 1 => 0
  | 2, 2 => -(t 1 3 + t 3 4)
  | 2, 3 => (t 5 4 + t 0 4) - (t 1 4 + t 3 4)
  | 2, 4 => t 0 5 + t 5 4
  | 3, 0 => t 0 5 + t 0 1
  | 3, 1 => -(t 2 3 + t 2 1)
  | 3, 2 => -(t 2 3 + t 3 1)
  | 3, 3 => 0
  | 3, 4 => t 0 5 + t 5 1
  | 4, 0 => t 0 3 + t 0 4
  | 4, 1 => -(t 1 2 + t 2 4)
  | 4, 2 => t 0 3 + t 3 4
  | 4, 3 => (t 0 4 + t 3 4) - (t 1 4 + t 2 4)
  | 4, 4 => 0

/-- Modified Newton map `T(z) = z - M * G(z)`. -/
noncomputable def T (z : Fin 5 → ℝ) : Fin 5 → ℝ := z - M.mulVec (G z)

private lemma abs_toX_sub_le {z : Fin 5 → ℝ} (hz : z ∈ Metric.closedBall z0 rad) (p : Fin 6) :
    |toX z p - toX z0 p| ≤ rad := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hc : ∀ k : Fin 5, |z k - z0 k| ≤ rad := fun k =>
    (show |z k - z0 k| ≤ ‖z - z0‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - z0) k).trans hz
  fin_cases p
  · simpa [toX] using hc 0
  · simp only [toX]; norm_num [rad]
  · simpa [toX] using hc 1
  · simpa [toX] using hc 2
  · simpa [toX] using hc 3
  · simpa [toX] using hc 4

private lemma tanh_sub_le_2rad {z : Fin 5 → ℝ} (hz : z ∈ Metric.closedBall z0 rad) (p q : Fin 6) :
    |Real.tanh (toX z p + toX z q) - Real.tanh (toX z0 p + toX z0 q)| ≤ 2 * rad := by
  calc |Real.tanh (toX z p + toX z q) - Real.tanh (toX z0 p + toX z0 q)|
      ≤ |(toX z p + toX z q) - (toX z0 p + toX z0 q)| := tanh_lip _ _
    _ = |(toX z p - toX z0 p) + (toX z q - toX z0 q)| := by congr 1; ring
    _ ≤ |toX z p - toX z0 p| + |toX z q - toX z0 q| := abs_add_le _ _
    _ ≤ rad + rad := add_le_add (abs_toX_sub_le hz p) (abs_toX_sub_le hz q)
    _ = 2 * rad := by ring

set_option maxHeartbeats 800000 in
private lemma J0_close_L (j k : Fin 5) : |J z0 j k - L j k| ≤ 1 / 50000 := by
  have ht01 := t_pair_0_1; have ht02 := t_pair_0_2; have ht03 := t_pair_0_3
  have ht04 := t_pair_0_4; have ht05 := t_pair_0_5; have ht12 := t_pair_1_2
  have ht13 := t_pair_1_3; have ht14 := t_pair_1_4; have ht15 := t_pair_1_5
  have ht23 := t_pair_2_3; have ht24 := t_pair_2_4; have ht25 := t_pair_2_5
  have ht34 := t_pair_3_4; have ht35 := t_pair_3_5; have ht45 := t_pair_4_5
  have h10 : toX z0 1 + toX z0 0 = -609811 / 500000 := by simp [toX, z0, x1]; norm_num
  have h20 : toX z0 2 + toX z0 0 = 8473 / 1000000 := by simp [toX, z0, x1]; norm_num
  have h30 : toX z0 3 + toX z0 0 = 308933 / 200000 := by simp [toX, z0, x1]; norm_num
  have h40 : toX z0 4 + toX z0 0 = 37083 / 20000 := by simp [toX, z0, x1]; norm_num
  have h50 : toX z0 5 + toX z0 0 = 3081307 / 1000000 := by simp [toX, z0, x1]; norm_num
  have h01 : toX z0 0 + toX z0 1 = -609811 / 500000 := by rw [add_comm]; exact h10
  have h02 : toX z0 0 + toX z0 2 = 8473 / 1000000 := by rw [add_comm]; exact h20
  have h03 : toX z0 0 + toX z0 3 = 308933 / 200000 := by rw [add_comm]; exact h30
  have h04 : toX z0 0 + toX z0 4 = 37083 / 20000 := by rw [add_comm]; exact h40
  have h05 : toX z0 0 + toX z0 5 = 3081307 / 1000000 := by rw [add_comm]; exact h50
  have h12 : toX z0 1 + toX z0 2 = 311339 / 200000 := by simp [toX, z0, x1]; norm_num
  have h13 : toX z0 1 + toX z0 3 = 3092887 / 1000000 := by simp [toX, z0, x1]; norm_num
  have h14 : toX z0 1 + toX z0 4 = 850593 / 250000 := by simp [toX, z0, x1]; norm_num
  have h15 : toX z0 1 + toX z0 5 = 4629529 / 1000000 := by simp [toX, z0, x1]; norm_num
  have h21 : toX z0 2 + toX z0 1 = 311339 / 200000 := by rw [add_comm]; exact h12
  have h31 : toX z0 3 + toX z0 1 = 3092887 / 1000000 := by rw [add_comm]; exact h13
  have h41 : toX z0 4 + toX z0 1 = 850593 / 250000 := by rw [add_comm]; exact h14
  have h51 : toX z0 5 + toX z0 1 = 4629529 / 1000000 := by rw [add_comm]; exact h15
  have h23 : toX z0 2 + toX z0 3 = 2160491 / 500000 := by simp [toX, z0, x1]; norm_num
  have h24 : toX z0 2 + toX z0 4 = 4630467 / 1000000 := by simp [toX, z0, x1]; norm_num
  have h25 : toX z0 2 + toX z0 5 = 732203 / 125000 := by simp [toX, z0, x1]; norm_num
  have h32 : toX z0 3 + toX z0 2 = 2160491 / 500000 := by rw [add_comm]; exact h23
  have h42 : toX z0 4 + toX z0 2 = 4630467 / 1000000 := by rw [add_comm]; exact h24
  have h52 : toX z0 5 + toX z0 2 = 732203 / 125000 := by rw [add_comm]; exact h25
  have h34 : toX z0 3 + toX z0 4 = 6166659 / 1000000 := by simp [toX, z0, x1]; norm_num
  have h35 : toX z0 3 + toX z0 5 = 924227 / 125000 := by simp [toX, z0, x1]; norm_num
  have h43 : toX z0 4 + toX z0 3 = 6166659 / 1000000 := by rw [add_comm]; exact h34
  have h53 : toX z0 5 + toX z0 3 = 924227 / 125000 := by rw [add_comm]; exact h35
  have h45 : toX z0 4 + toX z0 5 = 7703301 / 1000000 := by simp [toX, z0, x1]; norm_num
  have h54 : toX z0 5 + toX z0 4 = 7703301 / 1000000 := by rw [add_comm]; exact h45
  fin_cases j <;> fin_cases k <;>
    (simp only [J, L, h01, h02, h03, h04, h05, h10, h20, h30, h40, h50,
                h12, h13, h14, h15, h21, h31, h41, h51,
                h23, h24, h25, h32, h42, h52, h34, h35, h43, h53, h45, h54];
     rw [abs_le]; constructor <;>
     linarith [ht01.1, ht01.2, ht02.1, ht02.2, ht03.1, ht03.2, ht04.1, ht04.2, ht05.1, ht05.2,
               ht12.1, ht12.2, ht13.1, ht13.2, ht14.1, ht14.2, ht15.1, ht15.2,
               ht23.1, ht23.2, ht24.1, ht24.2, ht25.1, ht25.2,
               ht34.1, ht34.2, ht35.1, ht35.2, ht45.1, ht45.2])

private lemma J_row_diff_sum_le {z : Fin 5 → ℝ} (hz : z ∈ Metric.closedBall z0 rad) (j : Fin 5) :
    ∑ k : Fin 5, |J z j k - J z0 j k| ≤ 24 * rad := by
  have h := fun p q => tanh_sub_le_2rad hz p q
  have hneg2 : ∀ a b c d : ℝ, |(-(a + b)) - (-(c + d))| ≤ |a - c| + |b - d| := fun a b c d => by
    rw [show (-(a + b)) - (-(c + d)) = -(a - c) + -(b - d) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
  have hpos2 : ∀ a b c d : ℝ, |(a + b) - (c + d)| ≤ |a - c| + |b - d| := fun a b c d => by
    rw [show (a + b) - (c + d) = (a - c) + (b - d) by ring]
    exact abs_add_le _ _
  have hdiff4 : ∀ a b c d e f g h' : ℝ,
      |((a + b) - (c + d)) - ((e + f) - (g + h'))| ≤ |a - e| + |b - f| + |c - g| + |d - h'| :=
    fun a b c d e f g h' => by
      rw [show ((a + b) - (c + d)) - ((e + f) - (g + h')) = ((a - e) + (b - f)) + (-(c - g) + -(d - h')) by ring]
      exact (abs_add_le _ _).trans (by
        have h1 := abs_add_le (a - e) (b - f)
        have h2 := abs_add_le (-(c - g)) (-(d - h'))
        rw [abs_neg, abs_neg] at h2; linarith)
  rw [Fin.sum_univ_five]
  fin_cases j
  · simp only [J, sub_self, abs_zero, zero_add]
    linarith [hneg2 (Real.tanh (toX z 2 + toX z 4)) (Real.tanh (toX z 2 + toX z 3)) (Real.tanh (toX z0 2 + toX z0 4)) (Real.tanh (toX z0 2 + toX z0 3)),
              hdiff4 (Real.tanh (toX z 1 + toX z 3)) (Real.tanh (toX z 5 + toX z 3)) (Real.tanh (toX z 2 + toX z 3)) (Real.tanh (toX z 4 + toX z 3)) (Real.tanh (toX z0 1 + toX z0 3)) (Real.tanh (toX z0 5 + toX z0 3)) (Real.tanh (toX z0 2 + toX z0 3)) (Real.tanh (toX z0 4 + toX z0 3)),
              hneg2 (Real.tanh (toX z 2 + toX z 4)) (Real.tanh (toX z 4 + toX z 3)) (Real.tanh (toX z0 2 + toX z0 4)) (Real.tanh (toX z0 4 + toX z0 3)),
              hpos2 (Real.tanh (toX z 1 + toX z 5)) (Real.tanh (toX z 5 + toX z 3)) (Real.tanh (toX z0 1 + toX z0 5)) (Real.tanh (toX z0 5 + toX z0 3)),
              h 2 4, h 2 3, h 1 3, h 5 3, h 4 3, h 1 5, show (0 : ℝ) ≤ rad by norm_num [rad]]
  · simp only [J]
    linarith [hdiff4 (Real.tanh (toX z 2 + toX z 0)) (Real.tanh (toX z 5 + toX z 0)) (Real.tanh (toX z 3 + toX z 0)) (Real.tanh (toX z 4 + toX z 0)) (Real.tanh (toX z0 2 + toX z0 0)) (Real.tanh (toX z0 5 + toX z0 0)) (Real.tanh (toX z0 3 + toX z0 0)) (Real.tanh (toX z0 4 + toX z0 0)),
              hpos2 (Real.tanh (toX z 2 + toX z 5)) (Real.tanh (toX z 2 + toX z 0)) (Real.tanh (toX z0 2 + toX z0 5)) (Real.tanh (toX z0 2 + toX z0 0)),
              hneg2 (Real.tanh (toX z 3 + toX z 4)) (Real.tanh (toX z 3 + toX z 0)) (Real.tanh (toX z0 3 + toX z0 4)) (Real.tanh (toX z0 3 + toX z0 0)),
              hneg2 (Real.tanh (toX z 3 + toX z 4)) (Real.tanh (toX z 4 + toX z 0)) (Real.tanh (toX z0 3 + toX z0 4)) (Real.tanh (toX z0 4 + toX z0 0)),
              hpos2 (Real.tanh (toX z 2 + toX z 5)) (Real.tanh (toX z 5 + toX z 0)) (Real.tanh (toX z0 2 + toX z0 5)) (Real.tanh (toX z0 5 + toX z0 0)),
              h 2 0, h 5 0, h 3 0, h 4 0, h 2 5, h 3 4, show (0 : ℝ) ≤ rad by norm_num [rad]]
  · simp only [J, sub_self, abs_zero, add_zero]
    linarith [hpos2 (Real.tanh (toX z 0 + toX z 5)) (Real.tanh (toX z 0 + toX z 4)) (Real.tanh (toX z0 0 + toX z0 5)) (Real.tanh (toX z0 0 + toX z0 4)),
              hneg2 (Real.tanh (toX z 1 + toX z 3)) (Real.tanh (toX z 3 + toX z 4)) (Real.tanh (toX z0 1 + toX z0 3)) (Real.tanh (toX z0 3 + toX z0 4)),
              hdiff4 (Real.tanh (toX z 5 + toX z 4)) (Real.tanh (toX z 0 + toX z 4)) (Real.tanh (toX z 1 + toX z 4)) (Real.tanh (toX z 3 + toX z 4)) (Real.tanh (toX z0 5 + toX z0 4)) (Real.tanh (toX z0 0 + toX z0 4)) (Real.tanh (toX z0 1 + toX z0 4)) (Real.tanh (toX z0 3 + toX z0 4)),
              hpos2 (Real.tanh (toX z 0 + toX z 5)) (Real.tanh (toX z 5 + toX z 4)) (Real.tanh (toX z0 0 + toX z0 5)) (Real.tanh (toX z0 5 + toX z0 4)),
              h 0 5, h 0 4, h 1 3, h 3 4, h 5 4, h 1 4, show (0 : ℝ) ≤ rad by norm_num [rad]]
  · simp only [J, sub_self, abs_zero, add_zero]
    linarith [hpos2 (Real.tanh (toX z 0 + toX z 5)) (Real.tanh (toX z 0 + toX z 1)) (Real.tanh (toX z0 0 + toX z0 5)) (Real.tanh (toX z0 0 + toX z0 1)),
              hneg2 (Real.tanh (toX z 2 + toX z 3)) (Real.tanh (toX z 2 + toX z 1)) (Real.tanh (toX z0 2 + toX z0 3)) (Real.tanh (toX z0 2 + toX z0 1)),
              hneg2 (Real.tanh (toX z 2 + toX z 3)) (Real.tanh (toX z 3 + toX z 1)) (Real.tanh (toX z0 2 + toX z0 3)) (Real.tanh (toX z0 3 + toX z0 1)),
              hpos2 (Real.tanh (toX z 0 + toX z 5)) (Real.tanh (toX z 5 + toX z 1)) (Real.tanh (toX z0 0 + toX z0 5)) (Real.tanh (toX z0 5 + toX z0 1)),
              h 0 5, h 0 1, h 2 3, h 2 1, h 3 1, h 5 1, show (0 : ℝ) ≤ rad by norm_num [rad]]
  · simp only [J, sub_self, abs_zero, add_zero]
    linarith [hpos2 (Real.tanh (toX z 0 + toX z 3)) (Real.tanh (toX z 0 + toX z 4)) (Real.tanh (toX z0 0 + toX z0 3)) (Real.tanh (toX z0 0 + toX z0 4)),
              hneg2 (Real.tanh (toX z 1 + toX z 2)) (Real.tanh (toX z 2 + toX z 4)) (Real.tanh (toX z0 1 + toX z0 2)) (Real.tanh (toX z0 2 + toX z0 4)),
              hpos2 (Real.tanh (toX z 0 + toX z 3)) (Real.tanh (toX z 3 + toX z 4)) (Real.tanh (toX z0 0 + toX z0 3)) (Real.tanh (toX z0 3 + toX z0 4)),
              hdiff4 (Real.tanh (toX z 0 + toX z 4)) (Real.tanh (toX z 3 + toX z 4)) (Real.tanh (toX z 1 + toX z 4)) (Real.tanh (toX z 2 + toX z 4)) (Real.tanh (toX z0 0 + toX z0 4)) (Real.tanh (toX z0 3 + toX z0 4)) (Real.tanh (toX z0 1 + toX z0 4)) (Real.tanh (toX z0 2 + toX z0 4)),
              h 0 3, h 0 4, h 1 2, h 2 4, h 3 4, h 1 4, show (0 : ℝ) ≤ rad by norm_num [rad]]

private lemma row_norm_I_sub_ML_le (i : Fin 5) :
    ∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - (M * L) i k| ≤ 1 / 500 := by
  have hML : ∀ (a b : Fin 5), (M * L) a b =
      M a 0 * L 0 b + M a 1 * L 1 b + M a 2 * L 2 b + M a 3 * L 3 b + M a 4 * L 4 b := by
    intro a b; simp [Matrix.mul_apply, Fin.sum_univ_five]
  rw [Fin.sum_univ_five]
  simp only [hML]
  fin_cases i <;> norm_num [M, L, Fin.ext_iff]

private lemma row_norm_I_sub_MJ_le {z : Fin 5 → ℝ} (hz : z ∈ Metric.closedBall z0 rad) (i : Fin 5) :
    ∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 5, M i j * J z j k| ≤ 1 / 2 := by
  have hsplit : ∀ k : Fin 5,
      |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 5, M i j * J z j k| ≤
      |(if i = k then (1 : ℝ) else 0) - (M * L) i k| +
      ∑ j : Fin 5, |M i j| * (|J z j k - J z0 j k| + |J z0 j k - L j k|) := by
    intro k
    have heq : (if i = k then (1 : ℝ) else 0) - ∑ j : Fin 5, M i j * J z j k =
        ((if i = k then (1 : ℝ) else 0) - (M * L) i k) +
        -(∑ j : Fin 5, M i j * (J z j k - L j k)) := by
      simp only [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum; intro j _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc |J z j k - L j k| = |(J z j k - J z0 j k) + (J z0 j k - L j k)| := by congr 1; ring
      _ ≤ |J z j k - J z0 j k| + |J z0 j k - L j k| := abs_add_le _ _
  have hMrow : ∑ j : Fin 5, |M i j| ≤ 173 := by
    rw [Fin.sum_univ_five]; fin_cases i <;> norm_num [M]
  calc ∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 5, M i j * J z j k|
      ≤ ∑ k : Fin 5, (|(if i = k then (1 : ℝ) else 0) - (M * L) i k| +
          ∑ j : Fin 5, |M i j| * (|J z j k - J z0 j k| + |J z0 j k - L j k|)) :=
        Finset.sum_le_sum fun k _ => hsplit k
    _ = (∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - (M * L) i k|) +
        ∑ j : Fin 5, |M i j| * ((∑ k : Fin 5, |J z j k - J z0 j k|) +
          (∑ k : Fin 5, |J z0 j k - L j k|)) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 1 / 500 + ∑ j : Fin 5, |M i j| * (24 * rad + 5 * (1 / 50000)) := by
        apply add_le_add (row_norm_I_sub_ML_le i)
        apply Finset.sum_le_sum; intro j _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply add_le_add (J_row_diff_sum_le hz j)
        calc ∑ k : Fin 5, |J z0 j k - L j k|
            ≤ ∑ _k : Fin 5, (1 / 50000 : ℝ) := Finset.sum_le_sum fun k _ => J0_close_L j k
          _ = 5 * (1 / 50000) := by simp
    _ = 1 / 500 + (∑ j : Fin 5, |M i j|) * (24 * rad + 5 * (1 / 50000)) := by
        rw [← Finset.sum_mul]
    _ ≤ 1 / 500 + 173 * (24 * rad + 5 * (1 / 50000)) := by
        gcongr; norm_num [rad]
    _ ≤ 1 / 2 := by norm_num [rad]

private lemma hasDerivAt_F3_line (x y : Fin 5 → ℝ) (a b c : Fin 6) (s : ℝ) :
    let γ : ℝ → Fin 5 → ℝ := fun t => y + t • (x - y)
    let gx : Fin 6 → ℝ := fun p => toX x p - toX y p
    HasDerivAt (fun t => F3 (toX (γ t)) a b c)
      (Real.tanh (toX (γ s) a + toX (γ s) b) * (gx a + gx b) +
       Real.tanh (toX (γ s) b + toX (γ s) c) * (gx b + gx c) +
       Real.tanh (toX (γ s) c + toX (γ s) a) * (gx c + gx a)) s := by
  have htoX : ∀ p : Fin 6, HasDerivAt (fun t => toX (y + t • (x - y)) p) (toX x p - toX y p) s := by
    intro p
    fin_cases p
    · simpa [toX] using ((hasDerivAt_id s).mul_const (x 0 - y 0)).const_add (y 0)
    · simpa [toX, x1] using hasDerivAt_const s x1
    · simpa [toX] using ((hasDerivAt_id s).mul_const (x 1 - y 1)).const_add (y 1)
    · simpa [toX] using ((hasDerivAt_id s).mul_const (x 2 - y 2)).const_add (y 2)
    · simpa [toX] using ((hasDerivAt_id s).mul_const (x 3 - y 3)).const_add (y 3)
    · simpa [toX] using ((hasDerivAt_id s).mul_const (x 4 - y 4)).const_add (y 4)
  have hpair : ∀ p q : Fin 6,
      HasDerivAt (fun t => g (toX (y + t • (x - y)) p + toX (y + t • (x - y)) q))
        (Real.tanh (toX (y + s • (x - y)) p + toX (y + s • (x - y)) q) *
          ((toX x p - toX y p) + (toX x q - toX y q))) s := fun p q =>
    (hasDerivAt_g _).comp s ((htoX p).add (htoX q))
  exact ((hpair a b).add (hpair b c)).add (hpair c a)

private lemma hasDerivAt_G_line (x y : Fin 5 → ℝ) (j : Fin 5) (s : ℝ) :
    let γ : ℝ → Fin 5 → ℝ := fun t => y + t • (x - y)
    HasDerivAt (fun t => G (γ t) j) (∑ k : Fin 5, J (γ s) j k * (x k - y k)) s := by
  have h0 : ∀ z : Fin 5 → ℝ, toX z 0 = z 0 := fun _ => rfl
  have h1 : ∀ z : Fin 5 → ℝ, toX z 1 = x1 := fun _ => rfl
  have h2 : ∀ z : Fin 5 → ℝ, toX z 2 = z 1 := fun _ => rfl
  have h3 : ∀ z : Fin 5 → ℝ, toX z 3 = z 2 := fun _ => rfl
  have h4 : ∀ z : Fin 5 → ℝ, toX z 4 = z 3 := fun _ => rfl
  have h5 : ∀ z : Fin 5 → ℝ, toX z 5 = z 4 := fun _ => rfl
  fin_cases j
  · exact ((hasDerivAt_F3_line x y 1 5 3 s).sub (hasDerivAt_F3_line x y 2 4 3 s)).congr_deriv
      (by simp only [Fin.sum_univ_five, J, h0, h1, h2, h3, h4, h5];
          rw [add_comm ((y + s • (x - y)) 2) x1, add_comm ((y + s • (x - y)) 4) ((y + s • (x - y)) 2),
              add_comm ((y + s • (x - y)) 2) ((y + s • (x - y)) 1), add_comm ((y + s • (x - y)) 3) ((y + s • (x - y)) 2)];
          ring)
  · exact ((hasDerivAt_F3_line x y 2 5 0 s).sub (hasDerivAt_F3_line x y 3 4 0 s)).congr_deriv
      (by simp only [Fin.sum_univ_five, J, h0, h1, h2, h3, h4, h5];
          ring)
  · exact ((hasDerivAt_F3_line x y 0 5 4 s).sub (hasDerivAt_F3_line x y 1 3 4 s)).congr_deriv
      (by simp only [Fin.sum_univ_five, J, h0, h1, h2, h3, h4, h5];
          ring)
  · exact ((hasDerivAt_F3_line x y 0 5 1 s).sub (hasDerivAt_F3_line x y 2 3 1 s)).congr_deriv
      (by simp only [Fin.sum_univ_five, J, h0, h1, h2, h3, h4, h5];
          ring)
  · exact ((hasDerivAt_F3_line x y 0 3 4 s).sub (hasDerivAt_F3_line x y 1 2 4 s)).congr_deriv
      (by simp only [Fin.sum_univ_five, J, h0, h1, h2, h3, h4, h5];
          ring)

private lemma lip_le :
    ∀ x ∈ Metric.closedBall z0 rad, ∀ y ∈ Metric.closedBall z0 rad,
      ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  intro x hx y hy
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  let γ : ℝ → Fin 5 → ℝ := fun t => y + t • (x - y)
  let φ : ℝ → ℝ := fun t => T (γ t) i
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.closedBall z0 rad := by
    intro s hs
    have hconv := convex_closedBall z0 rad hy hx (by linarith [hs.2] : 0 ≤ 1 - s) hs.1 (by ring)
    convert hconv using 1
    ext k; simp [γ]; ring
  have hderiv : ∀ s : ℝ, HasDerivAt φ
      (∑ k : Fin 5, ((if i = k then (1 : ℝ) else 0) - ∑ j : Fin 5, M i j * J (γ s) j k) * (x k - y k)) s := by
    intro s
    have h1 : HasDerivAt (fun t => γ t i) (x i - y i) s := by
      simpa [γ] using ((hasDerivAt_id s).mul_const (x i - y i)).const_add (y i)
    have h2 : HasDerivAt (fun t => (M.mulVec (G (γ t))) i)
        (∑ j : Fin 5, M i j * (∑ k : Fin 5, J (γ s) j k * (x k - y k))) s := by
      exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_G_line x y j s).const_mul (M i j)
    have hsub : HasDerivAt φ (x i - y i - ∑ j : Fin 5, M i j * (∑ k : Fin 5, J (γ s) j k * (x k - y k))) s :=
      h1.sub h2
    refine hsub.congr_deriv ?_
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro j _; ring
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ k : Fin 5, ((if i = k then (1 : ℝ) else 0) - ∑ j : Fin 5, M i j * J (γ s) j k) * (x k - y k)‖ ≤
        (1 / 2 : ℝ) * ‖x - y‖ := by
    intro s hs
    rw [Real.norm_eq_abs]
    calc |∑ k : Fin 5, ((if i = k then (1 : ℝ) else 0) - ∑ j : Fin 5, M i j * J (γ s) j k) * (x k - y k)|
        ≤ ∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 5, M i j * J (γ s) j k| * |x k - y k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          apply Finset.sum_le_sum; intro k _; rw [abs_mul]
      _ ≤ ∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 5, M i j * J (γ s) j k| * ‖x - y‖ := by
          apply Finset.sum_le_sum; intro k _
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) k) (abs_nonneg _)
      _ = (∑ k : Fin 5, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 5, M i j * J (γ s) j k|) * ‖x - y‖ := by
          rw [← Finset.sum_mul]
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (row_norm_I_sub_MJ_le (hmem s hs) i) (norm_nonneg _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
    (s := Set.Icc (0 : ℝ) 1)
    (fun s _ => (hderiv s).hasDerivWithinAt)
    hbound
    (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num))
  have h1 : φ 1 = T x i := by simp [φ, γ]
  have h0 : φ 0 = T y i := by simp [φ, γ]
  simpa [h1, h0, Real.norm_eq_abs] using hmvt

/-- Main kernel-verified existence theorem: `G` has an exact real zero in `closedBall z0 (1 / 10000)`. -/
theorem exists_zero_G : ∃ z ∈ Metric.closedBall z0 rad, G z = 0 := by
  have hstep : ‖T z0 - z0‖ ≤ rad / 2 := by
    have : T z0 - z0 = -(M.mulVec (G z0)) := by simp [T]
    rw [this, norm_neg]
    exact step0_le
  have hmaps : Set.MapsTo T (Metric.closedBall z0 rad) (Metric.closedBall z0 rad) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    calc ‖T z - z0‖
        = ‖(T z - T z0) + (T z0 - z0)‖ := by abel_nf
      _ ≤ ‖T z - T z0‖ + ‖T z0 - z0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖z - z0‖ + rad / 2 :=
          add_le_add (lip_le z hz z0 (Metric.mem_closedBall_self (by norm_num [rad]))) hstep
      _ ≤ (1 / 2 : ℝ) * rad + rad / 2 := by linarith
      _ = rad := by ring
  let s := Metric.closedBall z0 rad
  have : CompleteSpace s := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty s := ⟨⟨z0, Metric.mem_closedBall_self (by norm_num [rad])⟩⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T s s) := by
    refine ⟨by norm_num, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Subtype.dist_eq, dist_eq_norm, Set.MapsTo.restrict, Subtype.map] using lip_le x.1 x.2 y.1 y.2
  let z_sub := hcontr.fixedPoint (hmaps.restrict T s s)
  have hfix : T z_sub.1 = z_sub.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hMG : M.mulVec (G z_sub.1) = 0 := sub_eq_self.mp (show z_sub.1 - M.mulVec (G z_sub.1) = z_sub.1 from hfix)
  exact ⟨z_sub.1, z_sub.2, M_mulVec_injective (by simpa using hMG)⟩

#check @exists_zero_G

private lemma exp_pow8_bounds (u lo hi : ℝ) (hu : |u| ≤ 1)
    (hlo_nn : 0 ≤ taylorExp 8 u - |u|^8 * (9 / (40320 * 8)))
    (hlo : lo ≤ (taylorExp 8 u - |u|^8 * (9 / (40320 * 8)))^8)
    (hhi : (taylorExp 8 u + |u|^8 * (9 / (40320 * 8)))^8 ≤ hi) :
    lo ≤ (Real.exp u)^8 ∧ (Real.exp u)^8 ≤ hi := by
  have hb := exp_taylor8_bounds u hu
  exact ⟨hlo.trans (pow_le_pow_left₀ hlo_nn hb.1 8), (pow_le_pow_left₀ (Real.exp_pos u).le hb.2 8).trans hhi⟩

private lemma exp_bounds_x1 :
    (11785 / 10000 : ℝ) ≤ Real.exp x1 ∧ Real.exp x1 ≤ (11787 / 10000 : ℝ) := by
  have hb := exp_taylor8_bounds x1 (by norm_num [x1])
  constructor
  · exact le_trans (by norm_num [x1, taylorExp, Finset.sum_range_succ, Nat.factorial]) hb.1
  · exact hb.2.trans (by norm_num [x1, taylorExp, Finset.sum_range_succ, Nat.factorial])

set_option maxHeartbeats 800000 in
/-- Complete kernel-verified geometric counterexample packaging `exists_zero_G`. -/
theorem exists_counterexample_geom :
    ∃ (u : ℝ) (ts : Fin 5 → ℝ),
      0 < u ∧
      -u < ts 0 ∧ ts 0 < 0 ∧
      u < ts 1 ∧ ts 1 < ts 2 ∧ ts 2 < ts 3 ∧ ts 3 < ts 4 ∧
      Function.Injective ts ∧
      -- Strict shortest chord between `P(u)` and `P(-u)` for all adjacent/key pairs:
      (let d0sq := 4 * (u^2 + u⁻¹^2)
       d0sq < (ts 1 - u)^2 + (u⁻¹ - (ts 1)⁻¹)^2 ∧
       d0sq < (-u - ts 0)^2 + ((ts 0)⁻¹ - (-u)⁻¹)^2 ∧
       d0sq < (ts 1 - ts 0)^2 + ((ts 0)⁻¹ - (ts 1)⁻¹)^2 ∧
       d0sq < (ts 2 - ts 1)^2 + ((ts 1)⁻¹ - (ts 2)⁻¹)^2 ∧
       d0sq < (ts 3 - ts 2)^2 + ((ts 2)⁻¹ - (ts 3)⁻¹)^2 ∧
       d0sq < (ts 4 - ts 3)^2 + ((ts 3)⁻¹ - (ts 4)⁻¹)^2) ∧
      -- Strict non-concyclicity across all 35 4-subsets of `{u, -u, ts 0, ts 1, ts 2, ts 3, ts 4}`:
      (let pts : Fin 7 → ℝ := ![u, -u, ts 0, ts 1, ts 2, ts 3, ts 4]
       ∀ a b c d : Fin 7, a < b → b < c → c < d → pts a * pts b * pts c * pts d ≠ 1) ∧
      -- Exact 5 independent circumradius collisions (`G z = 0`):
      (let x : Fin 6 → ℝ := ![Real.log (-ts 0), Real.log u, Real.log (ts 1), Real.log (ts 2), Real.log (ts 3), Real.log (ts 4)]
       F3 x 1 5 3 = F3 x 2 4 3 ∧
       F3 x 2 5 0 = F3 x 3 4 0 ∧
       F3 x 0 5 4 = F3 x 1 3 4 ∧
       F3 x 0 5 1 = F3 x 2 3 1 ∧
       F3 x 0 3 4 = F3 x 1 2 4) := by
  obtain ⟨z, hz, hGz⟩ := exists_zero_G
  have hc : ∀ k : Fin 5, |z k - z0 k| ≤ rad := fun k => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (show |z k - z0 k| ≤ ‖z - z0‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - z0) k).trans hz
  have hz0_b : (-1384022 / 1000000 : ℝ) ≤ z 0 ∧ z 0 ≤ (-1383822 / 1000000 : ℝ) := by
    have := abs_le.mp (hc 0); have h : z0 0 = -691961 / 500000 := rfl; rw [h] at this; unfold rad at this; constructor <;> linarith
  have hz1_b : (1392295 / 1000000 : ℝ) ≤ z 1 ∧ z 1 ≤ (1392495 / 1000000 : ℝ) := by
    have := abs_le.mp (hc 1); have h : z0 1 = 278479 / 200000 := rfl; rw [h] at this; unfold rad at this; constructor <;> linarith
  have hz2_b : (2928487 / 1000000 : ℝ) ≤ z 2 ∧ z 2 ≤ (2928687 / 1000000 : ℝ) := by
    have := abs_le.mp (hc 2); have h : z0 2 = 2928587 / 1000000 := rfl; rw [h] at this; unfold rad at this; constructor <;> linarith
  have hz3_b : (3237972 / 1000000 : ℝ) ≤ z 3 ∧ z 3 ≤ (3238172 / 1000000 : ℝ) := by
    have := abs_le.mp (hc 3); have h : z0 3 = 404759 / 125000 := rfl; rw [h] at this; unfold rad at this; constructor <;> linarith
  have hz4_b : (4465129 / 1000000 : ℝ) ≤ z 4 ∧ z 4 ≤ (4465329 / 1000000 : ℝ) := by
    have := abs_le.mp (hc 4); have h : z0 4 = 4465229 / 1000000 := rfl; rw [h] at this; unfold rad at this; constructor <;> linarith
  set u := Real.exp x1
  set s0 := Real.exp (z 0)
  set t1 := Real.exp (z 1)
  set t2 := Real.exp (z 2)
  set t3 := Real.exp (z 3)
  set t4 := Real.exp (z 4)
  have hu_b := exp_bounds_x1
  have hs0_b : (250 / 1000 : ℝ) ≤ s0 ∧ s0 ≤ (251 / 1000 : ℝ) := by
    have hlo : (250 / 1000 : ℝ) ≤ Real.exp (-1384022 / 1000000) := by
      have he : Real.exp (-1384022 / 1000000) = (Real.exp (-1384022 / 8000000)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he]
      exact (exp_pow8_bounds _ (250/1000) 1 (by norm_num)
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])).1
    have hhi : Real.exp (-1383822 / 1000000) ≤ (251 / 1000 : ℝ) := by
      have he : Real.exp (-1383822 / 1000000) = (Real.exp (-1383822 / 8000000)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he]
      exact (exp_pow8_bounds _ 0 (251/1000) (by norm_num)
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])).2
    exact ⟨hlo.trans (Real.exp_le_exp.mpr hz0_b.1), (Real.exp_le_exp.mpr hz0_b.2).trans hhi⟩
  have ht1_b : (4024 / 1000 : ℝ) ≤ t1 ∧ t1 ≤ (4025 / 1000 : ℝ) := by
    have hlo : (4024 / 1000 : ℝ) ≤ Real.exp (1392295 / 1000000) := by
      have he : Real.exp (1392295 / 1000000) = (Real.exp (1392295 / 8000000)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he]
      exact (exp_pow8_bounds _ (4024/1000) 5 (by norm_num)
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])).1
    have hhi : Real.exp (1392495 / 1000000) ≤ (4025 / 1000 : ℝ) := by
      have he : Real.exp (1392495 / 1000000) = (Real.exp (1392495 / 8000000)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he]
      exact (exp_pow8_bounds _ 0 (4025/1000) (by norm_num)
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])).2
    exact ⟨hlo.trans (Real.exp_le_exp.mpr hz1_b.1), (Real.exp_le_exp.mpr hz1_b.2).trans hhi⟩
  have ht2_b : (1869 / 100 : ℝ) ≤ t2 ∧ t2 ≤ (1871 / 100 : ℝ) := by
    have hlo : (1869 / 100 : ℝ) ≤ Real.exp (2928487 / 1000000) := by
      have he : Real.exp (2928487 / 1000000) = (Real.exp (2928487 / 8000000)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he]
      exact (exp_pow8_bounds _ (1869/100) 20 (by norm_num)
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])).1
    have hhi : Real.exp (2928687 / 1000000) ≤ (1871 / 100 : ℝ) := by
      have he : Real.exp (2928687 / 1000000) = (Real.exp (2928687 / 8000000)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he]
      exact (exp_pow8_bounds _ 0 (1871/100) (by norm_num)
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])).2
    exact ⟨hlo.trans (Real.exp_le_exp.mpr hz2_b.1), (Real.exp_le_exp.mpr hz2_b.2).trans hhi⟩
  have ht3_b : (2548 / 100 : ℝ) ≤ t3 ∧ t3 ≤ (2549 / 100 : ℝ) := by
    have hlo : (2548 / 100 : ℝ) ≤ Real.exp (3237972 / 1000000) := by
      have he : Real.exp (3237972 / 1000000) = (Real.exp (3237972 / 8000000)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he]
      exact (exp_pow8_bounds _ (2548/100) 27 (by norm_num)
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])).1
    have hhi : Real.exp (3238172 / 1000000) ≤ (2549 / 100 : ℝ) := by
      have he : Real.exp (3238172 / 1000000) = (Real.exp (3238172 / 8000000)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he]
      exact (exp_pow8_bounds _ 0 (2549/100) (by norm_num)
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])).2
    exact ⟨hlo.trans (Real.exp_le_exp.mpr hz3_b.1), (Real.exp_le_exp.mpr hz3_b.2).trans hhi⟩
  have ht4_b : (869 / 10 : ℝ) ≤ t4 ∧ t4 ≤ (870 / 10 : ℝ) := by
    have hlo : (869 / 10 : ℝ) ≤ Real.exp (4465129 / 1000000) := by
      have he : Real.exp (4465129 / 1000000) = (Real.exp (4465129 / 8000000)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he]
      exact (exp_pow8_bounds _ (869/10) 90 (by norm_num)
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])).1
    have hhi : Real.exp (4465329 / 1000000) ≤ (870 / 10 : ℝ) := by
      have he : Real.exp (4465329 / 1000000) = (Real.exp (4465329 / 8000000)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he]
      exact (exp_pow8_bounds _ 0 (870/10) (by norm_num)
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])
        (by norm_num [taylorExp, Finset.sum_range_succ, Nat.factorial])).2
    exact ⟨hlo.trans (Real.exp_le_exp.mpr hz4_b.1), (Real.exp_le_exp.mpr hz4_b.2).trans hhi⟩
  refine ⟨u, ![-s0, t1, t2, t3, t4], ?_⟩
  have hu_pos : 0 < u := Real.exp_pos _
  have hs0_pos : 0 < s0 := Real.exp_pos _
  have ht1_pos : 0 < t1 := Real.exp_pos _
  have ht2_pos : 0 < t2 := Real.exp_pos _
  have ht3_pos : 0 < t3 := Real.exp_pos _
  have ht4_pos : 0 < t4 := Real.exp_pos _
  have hord : -u < -s0 ∧ -s0 < 0 ∧ u < t1 ∧ t1 < t2 ∧ t2 < t3 ∧ t3 < t4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hinj : Function.Injective ![-s0, t1, t2, t3, t4] := by
    intro i j hij
    have hval : ![-s0, t1, t2, t3, t4] = (fun k : Fin 5 => match k with
      | 0 => -s0 | 1 => t1 | 2 => t2 | 3 => t3 | 4 => t4) := by
      ext k; fin_cases k <;> rfl
    rw [hval] at hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij <;> first | rfl | linarith
  have hd0_hi : 4 * (u^2 + u⁻¹^2) ≤ 8438 / 1000 := by
    have hinv_hi : u⁻¹ ≤ 10000 / 11785 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 11785 / 10000) hu_b.1
      rwa [inv_div] at h
    have hinv_nn : 0 ≤ u⁻¹ := inv_nonneg.mpr hu_pos.le
    nlinarith only [hu_b.2, hinv_hi, hinv_nn, hu_pos]
  have hd_ut1 : 8438 / 1000 < (t1 - u)^2 + (u⁻¹ - t1⁻¹)^2 := by
    have hu_inv_lo : 10000 / 11787 ≤ u⁻¹ := by
      have h := inv_anti₀ hu_pos hu_b.2; rwa [inv_div] at h
    have ht1_inv_hi : t1⁻¹ ≤ 1000 / 4024 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 4024 / 1000) ht1_b.1; rwa [inv_div] at h
    have ht1_inv_nn : 0 ≤ t1⁻¹ := inv_nonneg.mpr ht1_pos.le
    nlinarith only [ht1_b.1, hu_b.2, hu_inv_lo, ht1_inv_hi, ht1_inv_nn]
  have hd_su : 8438 / 1000 < (-u - (-s0))^2 + ((-s0)⁻¹ - (-u)⁻¹)^2 := by
    have hs0_inv_lo : 1000 / 251 ≤ s0⁻¹ := by
      have h := inv_anti₀ hs0_pos hs0_b.2; rwa [inv_div] at h
    have hu_inv_hi : u⁻¹ ≤ 10000 / 11785 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 11785 / 10000) hu_b.1; rwa [inv_div] at h
    have hsub : (-s0)⁻¹ - (-u)⁻¹ = u⁻¹ - s0⁻¹ := by simp [inv_neg]; ring
    rw [hsub]
    nlinarith only [hs0_inv_lo, hu_inv_hi, sq_nonneg (-u - (-s0))]
  have hd_st1 : 8438 / 1000 < (t1 - (-s0))^2 + ((-s0)⁻¹ - t1⁻¹)^2 := by
    nlinarith only [ht1_b.1, hs0_b.1, sq_nonneg ((-s0)⁻¹ - t1⁻¹)]
  have hd_12 : 8438 / 1000 < (t2 - t1)^2 + (t1⁻¹ - t2⁻¹)^2 := by
    nlinarith only [ht2_b.1, ht1_b.2, sq_nonneg (t1⁻¹ - t2⁻¹)]
  have hd_23 : 8438 / 1000 < (t3 - t2)^2 + (t2⁻¹ - t3⁻¹)^2 := by
    nlinarith only [ht3_b.1, ht2_b.2, sq_nonneg (t2⁻¹ - t3⁻¹)]
  have hd_34 : 8438 / 1000 < (t4 - t3)^2 + (t3⁻¹ - t4⁻¹)^2 := by
    nlinarith only [ht4_b.1, ht3_b.2, sq_nonneg (t3⁻¹ - t4⁻¹)]
  have hnonc : ∀ a b c d : Fin 7, a < b → b < c → c < d →
      (![u, -u, -s0, t1, t2, t3, t4] a) * (![u, -u, -s0, t1, t2, t3, t4] b) *
      (![u, -u, -s0, t1, t2, t3, t4] c) * (![u, -u, -s0, t1, t2, t3, t4] d) ≠ 1 := by
    let loI : Fin 7 → Int := fun k => match k with
      | 0 => 164300 | 1 => 164300 | 2 => -1384022 | 3 => 1392295
      | 4 => 2928487 | 5 => 3237972 | 6 => 4465129
    let hiI : Fin 7 → Int := fun k => match k with
      | 0 => 164300 | 1 => 164300 | 2 => -1383822 | 3 => 1392495
      | 4 => 2928687 | 5 => 3238172 | 6 => 4465329
    let lp : Fin 7 → ℝ := fun k => match k with
      | 0 => x1 | 1 => x1 | 2 => z 0 | 3 => z 1 | 4 => z 2 | 5 => z 3 | 6 => z 4
    have hdec : ∀ a b c d : Fin 7, a < b → b < c → c < d →
        hiI a + hiI b + hiI c + hiI d < 0 ∨ 0 < loI a + loI b + loI c + loI d := by
      decide
    have hlp_b : ∀ k : Fin 7, (loI k : ℝ) / 1000000 ≤ lp k ∧ lp k ≤ (hiI k : ℝ) / 1000000 := by
      intro k; fin_cases k <;> dsimp only [loI, hiI, lp] <;> norm_num [x1]
      · constructor <;> linarith only [hz0_b.1, hz0_b.2]
      · constructor <;> linarith only [hz1_b.1, hz1_b.2]
      · exact hz2_b
      · constructor <;> linarith only [hz3_b.1, hz3_b.2]
      · exact hz4_b
    have habs_val : ∀ k : Fin 7,
        |![u, -u, -s0, t1, t2, t3, t4] k| = Real.exp (lp k) := by
      intro k; fin_cases k <;> simp [lp, u, s0, t1, t2, t3, t4, abs_of_pos (Real.exp_pos _)]
    intro a b c d hab hbc hcd heq
    have habs := congrArg abs heq
    simp only [abs_mul, abs_one, habs_val, ← Real.exp_add] at habs
    have hzero : lp a + lp b + lp c + lp d = 0 := Real.exp_injective (by simpa using habs)
    rcases hdec a b c d hab hbc hcd with hlt | hgt
    · have hr : ((hiI a + hiI b + hiI c + hiI d : Int) : ℝ) < 0 := by exact_mod_cast hlt
      push_cast at hr
      linarith [(hlp_b a).2, (hlp_b b).2, (hlp_b c).2, (hlp_b d).2]
    · have hr : (0 : ℝ) < ((loI a + loI b + loI c + loI d : Int) : ℝ) := by exact_mod_cast hgt
      push_cast at hr
      linarith [(hlp_b a).1, (hlp_b b).1, (hlp_b c).1, (hlp_b d).1]
  have hG_eq : ∀ j : Fin 5, G z j = 0 := fun j => congrFun hGz j
  have hlog : (![Real.log (-(-s0)), Real.log u, Real.log t1, Real.log t2, Real.log t3, Real.log t4] : Fin 6 → ℝ) = toX z := by
    ext k; fin_cases k <;> simp [toX, u, s0, t1, t2, t3, t4, Real.log_exp]
  refine ⟨hu_pos, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2,
    hinj,
    ⟨hd0_hi.trans_lt hd_ut1, hd0_hi.trans_lt hd_su, hd0_hi.trans_lt hd_st1,
     hd0_hi.trans_lt hd_12, hd0_hi.trans_lt hd_23, hd0_hi.trans_lt hd_34⟩,
    hnonc, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hlog]
  exact ⟨sub_eq_zero.mp (hG_eq 0), sub_eq_zero.mp (hG_eq 1), sub_eq_zero.mp (hG_eq 2),
         sub_eq_zero.mp (hG_eq 3), sub_eq_zero.mp (hG_eq 4)⟩

#check @exists_counterexample_geom

end DisproveR4H1R1H1Full
