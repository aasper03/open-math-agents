import DepthTwo
import WidthArithmetic

/-! The fixed-block normalization preserves the P verifier in R13's machine model. -/

namespace FixedWidthQBF

open BitstringEncoding ComplexityTheory Computability Turing StateTransition

private def first (z : List Bool) : List Bool :=
  match undelimit z with | none => [] | some (x, _) => x

private def rest (z : List Bool) : List Bool :=
  match undelimit z with | none => [] | some (_, w) => w

private def hasPair (z : List Bool) : Bool := (undelimit z).isSome

private def pair (a b : List Bool) : List Bool := delimit a ++ b

private theorem compPoly {A B C : Type} [BitstringEncoding A]
    [BitstringEncoding B] [BitstringEncoding C] {f : A → B} {g : B → C}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨machineF⟩ := hf
  obtain ⟨machineG⟩ := hg
  exact TM2CompProof.comp machineF machineG

private theorem pairPoly {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun z => pair (f z) (g z)) :=
  R13_H1_Append.isPolyTime_append_pair (compPoly hf R13_H1_Lift.isPolyTime_delimit) hg

private def checkBound (p : Polynomial ℕ) (code prior : List Bool) : Bool :=
  hasPair code && decide ((first code).length ≤ p.eval prior.length)

private theorem checkBoundPoly (p : Polynomial ℕ) {code prior : List Bool → List Bool}
    (hc : IsPolyTime code) (hp : IsPolyTime prior) :
    IsPolyTime (fun z => checkBound p (code z) (prior z)) := by
  obtain ⟨size, hs, hlen⟩ := R13_H1_Guard1.unary_eval_of_add_mul
    (fun hf hg => R13_H1_Append.isPolyTime_append_pair hf hg)
    (fun hf hg => R13_H1_Mul.isPolyTime_unary_mul_pair hf hg) p
  have hBound := R13_H1_Cmp.isPolyTime_len_le_pair
    (compPoly hc R13_H1_Closures.isPolyTime_undelimit_fst) (compPoly hp hs)
  have h := R13_H1_Binop.isPolyTime_and
    (compPoly hc R13_H1_Closures.isPolyTime_undelimit_isSome) hBound
  convert h using 1
  funext z
  simp only [checkBound, hasPair, first, Function.comp_apply, hlen]
  rfl

/-- The verifier consumes `delimit (delimit x ++ a) ++ b`. -/
def fixedVerifierPacked (p q : Polynomial ℕ) (M : DecisionProblem) (z : List Bool) : Bool :=
  let x := first (first z)
  let a := rest (first z)
  let b := rest z
  let prior := pair x (first a)
  if hasPair z && hasPair (first z) && checkBound p a x then
    if checkBound q b prior then M (pair prior (first b)) else true
  else false

theorem fixedVerifierPacked_correct (p q : Polynomial ℕ) (M : DecisionProblem)
    (x a b : List Bool) :
    fixedVerifierPacked p q M (delimit (delimit x ++ a) ++ b) =
      fixedVerifier p q M x a b := by
  simp only [fixedVerifierPacked, first, rest, hasPair, undelimit_delimit,
    Option.isSome_some, Bool.true_and]
  cases ha : undelimit a with
  | none => simp [fixedVerifier, decodeWitness, checkBound, hasPair, ha]
  | some outer =>
    obtain ⟨w, leftPad⟩ := outer
    cases hb : undelimit b with
    | none =>
      by_cases hOuter : w.length ≤ p.eval x.length <;>
        simp [fixedVerifier, decodeWitness, checkBound, hasPair, first, pair, ha, hb, hOuter]
    | some inner =>
      obtain ⟨v, rightPad⟩ := inner
      by_cases hOuter : w.length ≤ p.eval x.length <;>
        by_cases hInner : v.length ≤ q.eval (2 * x.length + 1 + w.length) <;>
        simp [fixedVerifier, decodeWitness, checkBound, hasPair, first, pair, ha, hb, hOuter, hInner]

theorem fixedVerifierPackedPoly (p q : Polynomial ℕ) (M : DecisionProblem)
    (hM : IsPolyTime M) : IsPolyTime (fixedVerifierPacked p q M) := by
  have hFirst : IsPolyTime first := R13_H1_Closures.isPolyTime_undelimit_fst
  have hRest : IsPolyTime rest := R13_H1_Lift.isPolyTime_undelimit_snd
  have hHasPair : IsPolyTime hasPair := R13_H1_Closures.isPolyTime_undelimit_isSome
  have hX := compPoly hFirst hFirst
  have hA := compPoly hFirst hRest
  have hPrior := pairPoly hX (compPoly hA hFirst)
  have hInput := pairPoly hPrior (compPoly hRest hFirst)
  have hOuter := R13_H1_Binop.isPolyTime_and
    (R13_H1_Binop.isPolyTime_and hHasPair (compPoly hFirst hHasPair))
    (checkBoundPoly p hA hX)
  have hInner := checkBoundPoly q hRest hPrior
  have hFalse := R13_H1_Closures.isPolyTime_const_false
  have hTrue := R13_H1_Binop.isPolyTime_not hFalse
  exact R13_H1_Binop.isPolyTime_ite_bool hOuter
    (R13_H1_Binop.isPolyTime_ite_bool hInner (compPoly hInput hM) hTrue) hFalse

private noncomputable def encodedInputLength (width : Polynomial ℕ) : Polynomial ℕ :=
  3 * (4 * Polynomial.X + 3 + 3 * width)

private theorem encodedInputLength_exact (width : Polynomial ℕ) (x a b : List Bool)
    (ha : a.length = width.eval x.length) (hb : b.length = width.eval x.length) :
    (bitEncode (delimit (delimit x ++ a) ++ b)).length =
      (encodedInputLength width).eval x.length := by
  rw [R13_H1_Closures.bitEncode_list_bool_length]
  simp only [encodedInputLength, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, List.length_append, length_delimit, ha, hb]
  omega

/-- Keep a machine's final configuration available at every later clock tick. -/
def paddedStep (tm : FinTM2) (cfg : tm.Cfg) : tm.Cfg :=
  (tm.step cfg).getD cfg

private theorem paddedStep_iterate_of_run (tm : FinTM2) (t : ℕ) (cfg final : tm.Cfg)
    (h : (flip bind tm.step)^[t] (some cfg) = some final) :
    (paddedStep tm)^[t] cfg = final := by
  induction t generalizing final with
  | zero => exact Option.some.inj h
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hp : (flip bind tm.step)^[t] (some cfg) with
    | none =>
      change (flip bind tm.step) ((flip bind tm.step)^[t] (some cfg)) = some final at h
      rw [hp] at h
      contradiction
    | some prev =>
      rw [ih prev hp]
      rw [hp] at h
      change tm.step prev = some final at h
      unfold paddedStep
      rw [h]
      rfl

private theorem paddedStep_halt (tm : FinTM2) (output : List (tm.Γ tm.k₁)) :
    paddedStep tm (haltList tm output) = haltList tm output := by
  rfl

/-- The verifier can be run for the same polynomial number of ticks on all
assignments for a fixed input. Halting earlier leaves the output unchanged. -/
theorem fixedVerifier_paddedClock (p q : Polynomial ℕ) (M : DecisionProblem)
    (hM : IsPolyTime M) :
    ∃ machine : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode
        (BitstringEncoding.toEncoding (α := Bool)).encode (fixedVerifierPacked p q M),
      ∃ clock : Polynomial ℕ, ∀ x a b : List Bool,
        a.length = (witnessWidth p q).eval x.length →
        b.length = (witnessWidth p q).eval x.length →
        (paddedStep machine.tm)^[(clock.eval x.length)]
          (initList machine.tm
            (List.map machine.inputAlphabet.invFun (bitEncode (delimit (delimit x ++ a) ++ b)))) =
          haltList machine.tm
            (List.map machine.outputAlphabet.invFun (bitEncode (fixedVerifier p q M x a b))) := by
  obtain ⟨machine⟩ := fixedVerifierPackedPoly p q M hM
  refine ⟨machine, machine.time.comp (encodedInputLength (witnessWidth p q)), ?_⟩
  intro x a b ha hb
  let z := delimit (delimit x ++ a) ++ b
  obtain ⟨⟨steps, hr⟩, htime⟩ := machine.outputsFun z
  have hlen := encodedInputLength_exact (witnessWidth p q) x a b ha hb
  change steps ≤ machine.time.eval (bitEncode z).length at htime
  rw [hlen, ← Polynomial.eval_comp] at htime
  have hrun := paddedStep_iterate_of_run machine.tm steps _ _ hr
  rw [show fixedVerifierPacked p q M z = fixedVerifier p q M x a b from
    fixedVerifierPacked_correct p q M x a b] at hrun
  let ticks := (machine.time.comp (encodedInputLength (witnessWidth p q))).eval x.length
  have hle : steps ≤ ticks := htime
  change (paddedStep machine.tm)^[steps]
    (initList machine.tm (List.map machine.inputAlphabet.invFun (bitEncode z))) =
      haltList machine.tm (List.map machine.outputAlphabet.invFun (bitEncode (fixedVerifier p q M x a b)))
    at hrun
  change (paddedStep machine.tm)^[ticks]
    (initList machine.tm (List.map machine.inputAlphabet.invFun (bitEncode z))) = _
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hrun]
  generalize ticks - steps = extra
  induction extra with
  | zero => rfl
  | succ extra ih => rw [Function.iterate_succ_apply', ih, paddedStep_halt]

end FixedWidthQBF
