import UniformQBF

/-! Normalize the witness domains in the R13 definition of `Σ₂` before compiling its verifier. -/

namespace FixedWidthQBF

open BitstringEncoding ComplexityTheory

private theorem eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

noncomputable def witnessWidth (p q : Polynomial ℕ) : Polynomial ℕ :=
  2 * (p + q.comp (2 * Polynomial.X + 1 + p)) + 1

private def encodeWitness (width : ℕ) (w : List Bool) : List Bool :=
  delimit w ++ List.replicate (width - (delimit w).length) false

def decodeWitness (bound : ℕ) (code : List Bool) : Option (List Bool) :=
  match undelimit code with
  | none => none
  | some (w, _) => if w.length ≤ bound then some w else none

private theorem decodeWitness_sound {bound : ℕ} {code w : List Bool}
    (h : decodeWitness bound code = some w) : w.length ≤ bound := by
  unfold decodeWitness at h
  cases hd : undelimit code with
  | none => simp [hd] at h
  | some pair =>
    obtain ⟨payload, tail⟩ := pair
    by_cases hp : payload.length ≤ bound <;> simp_all

private theorem encodeWitness_length (width : ℕ) (w : List Bool)
    (h : (delimit w).length ≤ width) : (encodeWitness width w).length = width := by
  simp only [encodeWitness, List.length_append, List.length_replicate]
  omega

private theorem decodeWitness_encode (width bound : ℕ) (w : List Bool)
    (h : w.length ≤ bound) : decodeWitness bound (encodeWitness width w) = some w := by
  simp [decodeWitness, encodeWitness, h]

private theorem outerFits (p q : Polynomial ℕ) (x w : List Bool)
    (hw : w.length ≤ p.eval x.length) :
    (delimit w).length ≤ (witnessWidth p q).eval x.length := by
  simp only [witnessWidth, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_one, length_delimit]
  omega

private theorem innerFits (p q : Polynomial ℕ) (x w v : List Bool)
    (hw : w.length ≤ p.eval x.length)
    (hv : v.length ≤ q.eval (delimit x ++ w).length) :
    (delimit v).length ≤ (witnessWidth p q).eval x.length := by
  have hlen : (delimit x ++ w).length ≤ 2 * x.length + 1 + p.eval x.length := by
    simp only [List.length_append, length_delimit]
    omega
  have hq := hv.trans (eval_mono_nat q hlen)
  simp only [witnessWidth, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_X, length_delimit]
  omega

/-- Ill-formed outer witnesses reject. Ill-formed inner witnesses accept. -/
def fixedVerifier (p q : Polynomial ℕ) (M : DecisionProblem) (x a b : List Bool) : Bool :=
  match decodeWitness (p.eval x.length) a with
  | none => false
  | some w =>
    let prior := delimit x ++ w
    match decodeWitness (q.eval prior.length) b with
    | none => true
    | some v => M (delimit prior ++ v)

theorem fixedVerifier_iff (p q : Polynomial ℕ) (M : DecisionProblem) (x : List Bool) :
    (∃ w : List Bool, w.length ≤ p.eval x.length ∧
      ∀ v : List Bool, v.length ≤ q.eval (delimit x ++ w).length →
        M (delimit (delimit x ++ w) ++ v) = true) ↔
    (∃ a : List Bool, a.length = (witnessWidth p q).eval x.length ∧
      ∀ b : List Bool, b.length = (witnessWidth p q).eval x.length →
        fixedVerifier p q M x a b = true) := by
  let width := (witnessWidth p q).eval x.length
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨encodeWitness width w, encodeWitness_length _ _ (outerFits p q x w hw), ?_⟩
    intro b _
    rw [fixedVerifier, decodeWitness_encode _ _ _ hw]
    cases hb : decodeWitness (q.eval (delimit x ++ w).length) b with
    | none => simp only [hb]
    | some v => simpa only [hb] using h v (decodeWitness_sound hb)
  · rintro ⟨a, _, h⟩
    cases ha : decodeWitness (p.eval x.length) a with
    | none =>
      have fail := h (List.replicate width false) (List.length_replicate ..)
      simp [fixedVerifier, ha] at fail
    | some w =>
      have hw := decodeWitness_sound ha
      refine ⟨w, hw, fun v hv => ?_⟩
      have hvfit := encodeWitness_length width v (innerFits p q x w v hw hv)
      have good := h (encodeWitness width v) hvfit
      simpa only [fixedVerifier, ha, decodeWitness_encode _ _ _ hv] using good

/-- Every `Σ₂` predicate has the fixed-block semantics used by the QBF evaluator.
The original P verifier remains explicit for the subsequent formula compilation. -/
theorem sigmaTwo_fixedWitnesses (L : DecisionProblem) (hL : inSigma 2 L) :
    ∃ (p q : Polynomial ℕ) (M : DecisionProblem), M ∈ P ∧
      ∀ x : List Bool, L x = true ↔
        ∃ a : List Bool, a.length = (witnessWidth p q).eval x.length ∧
          ∀ b : List Bool, b.length = (witnessWidth p q).eval x.length →
            fixedVerifier p q M x a b = true := by
  classical
  obtain ⟨p, V, hV, hLiff⟩ := hL
  obtain ⟨q, M, hM, hViff⟩ := hV
  refine ⟨p, q, M, hM, fun x => ?_⟩
  rw [hLiff, ← fixedVerifier_iff]
  have hterm (w : List Bool) :
      V (delimit x ++ w) = false ↔
        ∀ v : List Bool, v.length ≤ q.eval (delimit x ++ w).length →
          M (delimit (delimit x ++ w) ++ v) = true := by
    rw [← Bool.not_eq_true, hViff]
    simp only [not_exists, not_and, Bool.not_eq_false]
  simp only [hterm]

end FixedWidthQBF
