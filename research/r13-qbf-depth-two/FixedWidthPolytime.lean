import FixedWidthQBF
import MatrixToolkit

/-! Polynomial-time evaluation of fixed-width packed QBF matrices. -/

namespace FixedWidthQBF

open BitstringEncoding ComplexityTheory Computability Turing StateTransition

private theorem polyComp {A B C : Type} [BitstringEncoding A]
    [BitstringEncoding B] [BitstringEncoding C] {f : A → B} {g : B → C}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨machineF⟩ := hf
  obtain ⟨machineG⟩ := hg
  exact TM2CompProof.comp machineF machineG

private def singletonTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ :=
    .pop () (fun _ bit => bit.getD false) <|
    .push () (fun _ => false) <|
    .push () id <|
    .push () (fun _ => true) <|
    .load (fun _ => false) .halt

private theorem singletonPoly : IsPolyTime (fun b : Bool => [b]) := by
  refine ⟨{ tm := singletonTM
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 1
            outputsFun := fun b => ⟨⟨1, ?_⟩, by simp⟩ }⟩
  cases b <;> rfl

private theorem nilPoly : IsPolyTime (fun _ : List Bool => ([] : List Bool)) :=
  R13_H1_IteList.isPolyTime_ite_list_nil R13_H1_Closures.isPolyTime_const_false isPolyTime_id

private theorem zerosPoly (n : ℕ) :
    IsPolyTime (fun _ : List Bool => List.replicate n false) := by
  induction n with
  | zero => exact nilPoly
  | succ n ih =>
    have single := polyComp R13_H1_Closures.isPolyTime_const_false singletonPoly
    simpa only [Function.comp_apply, List.replicate_succ, List.singleton_append] using
      R13_H1_Append.isPolyTime_append_pair single ih

private theorem bitAtPoly (i : ℕ) : IsPolyTime (fun w : List Bool => w.getD i false) := by
  have hPack := R13_H1_Append.isPolyTime_append_pair
    (polyComp (zerosPoly i) R13_H1_Lift.isPolyTime_delimit) isPolyTime_id
  have hLookup := polyComp hPack R13_H2_CNF_TM.isPolyTime_lookup_pair
  convert hLookup using 1
  funext w
  simp [R13_H2_CNF_TM.lookupUnary_eq_getD]

private theorem normalize_cons (n : ℕ) (b : Bool) (w : List Bool) :
    normalize (n + 1) (b :: w) = b :: normalize n w := by
  unfold normalize
  rw [List.cons_append, List.take_succ_cons, List.replicate_add, ← List.append_assoc,
    List.take_append_of_le_length (by simp)]

private theorem normalize_succ (n : ℕ) (w : List Bool) :
    normalize (n + 1) w = normalize n w ++ [w.getD n false] := by
  induction n generalizing w with
  | zero => cases w <;> rfl
  | succ n ih =>
    cases w with
    | nil =>
      have rep (i : ℕ) : normalize i [] = List.replicate i false := by
        unfold normalize
        rw [List.nil_append, List.take_of_length_le (by simp)]
      rw [rep, rep, List.replicate_add]
      rfl
    | cons b w =>
      rw [normalize_cons, normalize_cons, List.getD_cons_succ, ih]
      rfl

/-- The runtime polynomial can depend on the chosen width. -/
theorem normalizePoly (n : ℕ) : IsPolyTime (normalize n) := by
  induction n with
  | zero => exact nilPoly
  | succ n ih =>
    have h := R13_H1_Append.isPolyTime_append_pair ih (polyComp (bitAtPoly n) singletonPoly)
    convert h using 1
    funext w
    exact normalize_succ n w

private def parsedInput (widths : List ℕ) (z : List Bool) : List Bool :=
  match readPacked widths z with | none => [] | some (x, _) => x

private def parsedAssignment (widths : List ℕ) (z : List Bool) : List Bool :=
  match readPacked widths z with | none => [] | some (_, ws) => ws.reverse.flatten

private theorem readPackedIsSomePoly (widths : List ℕ) :
    IsPolyTime (fun z => (readPacked widths z).isSome) := by
  induction widths with
  | nil =>
    simpa only [readPacked, Option.isSome_some, Bool.not_false] using
      R13_H1_Binop.isPolyTime_not R13_H1_Closures.isPolyTime_const_false
  | cons width widths ih =>
    have h := R13_H1_Binop.isPolyTime_and R13_H1_Closures.isPolyTime_undelimit_isSome
      (polyComp R13_H1_Closures.isPolyTime_undelimit_fst ih)
    convert h using 1
    funext z
    cases hz : undelimit z <;> simp [readPacked, hz]

private theorem parsedInputPoly (widths : List ℕ) : IsPolyTime (parsedInput widths) := by
  induction widths with
  | nil => exact isPolyTime_id
  | cons width widths ih =>
    have h := R13_H1_IteList.isPolyTime_ite_list_nil R13_H1_Closures.isPolyTime_undelimit_isSome
      (polyComp R13_H1_Closures.isPolyTime_undelimit_fst ih)
    convert h using 1
    funext z
    cases hz : undelimit z with
    | none => simp [parsedInput, readPacked, hz]
    | some pair =>
      cases hr : readPacked widths pair.1 <;> simp [parsedInput, readPacked, hz, hr]

private theorem parsedAssignmentPoly (widths : List ℕ) :
    IsPolyTime (parsedAssignment widths) := by
  induction widths with
  | nil => exact nilPoly
  | cons width widths ih =>
    have hAssign := R13_H1_Append.isPolyTime_append_pair
      (polyComp R13_H1_Closures.isPolyTime_undelimit_fst ih)
      (polyComp R13_H1_Lift.isPolyTime_undelimit_snd (normalizePoly width))
    have h := R13_H1_IteList.isPolyTime_ite_list_nil (readPackedIsSomePoly (width :: widths)) hAssign
    convert h using 1
    funext z
    cases hz : undelimit z with
    | none => simp [parsedAssignment, readPacked, hz]
    | some pair =>
      cases hr : readPacked widths pair.1 <;>
        simp [parsedAssignment, readPacked, hz, hr]

/-- A fixed list of witness widths gives a polynomial-time matrix whenever the
matrix on a packed input and concatenated assignment is polynomial time. -/
theorem packedMatrixPoly (reverseWidths : List ℕ) (eval : List Bool → List Bool → Bool)
    (hEval : IsPolyTime (fun z => match undelimit z with
      | none => false
      | some (input, assign) => eval input assign)) :
    IsPolyTime (packedMatrix reverseWidths (fun input blocks => eval input blocks.flatten)) := by
  have hPacked := R13_H1_Append.isPolyTime_append_pair
    (polyComp (parsedInputPoly reverseWidths) R13_H1_Lift.isPolyTime_delimit)
    (parsedAssignmentPoly reverseWidths)
  have h := R13_H1_Binop.isPolyTime_and (readPackedIsSomePoly reverseWidths) (polyComp hPacked hEval)
  convert h using 1
  funext z
  cases hz : readPacked reverseWidths z <;>
    simp [packedMatrix, parsedInput, parsedAssignment, hz]

theorem packedCNFPoly (reverseWidths : List ℕ) :
    IsPolyTime (packedMatrix reverseWidths (fun input blocks =>
      R13_H2_QBF_H1_Full.evalCNF_unary blocks.flatten input)) :=
  packedMatrixPoly reverseWidths (fun input assign => R13_H2_QBF_H1_Full.evalCNF_unary assign input)
    R13_H2_QBF_H1_Full.isPolyTime_evalCNF_pair

/-- The hierarchy convention used by the R13 reductions. -/
def inSigma : ℕ → DecisionProblem → Prop :=
  Nat.rec (fun L => L ∈ P)
    (fun _ prev L =>
      ∃ (p : Polynomial ℕ) (V : DecisionProblem), prev V ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (delimit x ++ w) = false)

noncomputable def truthLanguage (base : DecisionProblem) (k : ℕ) : DecisionProblem :=
  fun x => open Classical in decide (rawTruth base k x)

theorem rawTruth_inSigma (base : DecisionProblem) (hBase : IsPolyTime base) (k : ℕ) :
    inSigma k (truthLanguage base k) := by
  classical
  induction k with
  | zero =>
    have h : truthLanguage base 0 = base := by
      funext x
      cases hb : base x <;> simp [truthLanguage, rawTruth, hb]
    rw [h]
    exact hBase
  | succ k ih =>
    refine ⟨Polynomial.X, truthLanguage base k, ih, fun x => ?_⟩
    simp only [truthLanguage, Polynomial.eval_X, decide_eq_false_iff_not]
    exact decide_eq_true_iff

/-- For the chosen width list, the corrected CNF language lies in the intended level. -/
theorem fixedCNF_inSigma (widths : List ℕ) :
    inSigma widths.length (truthLanguage (packedMatrix widths.reverse (fun input blocks =>
      R13_H2_QBF_H1_Full.evalCNF_unary blocks.flatten input)) widths.length) :=
  rawTruth_inSigma _ (packedCNFPoly widths.reverse) widths.length

/-- The former two-block counterexample is false once each block owns exactly one bit. -/
theorem oneBitCounterexampleClosed :
    let enc : List Bool := delimit (delimit (delimit [false] ++ [true]))
    ¬ rawTruth (packedMatrix [1, 1] (fun input blocks =>
      R13_H2_QBF_H1_Full.evalCNF_unary blocks.flatten input)) 2 enc := by
  dsimp only
  have hwidth (width : ℕ) (h : width ∈ ([1, 1] : List ℕ)) :
      width ≤ (delimit (delimit (delimit [false] ++ [true]))).length := by
    have he : width = 1 := by simpa using h
    subst width
    decide
  change ¬ rawTruth (packedMatrix ([1, 1] : List ℕ).reverse
    (fun input blocks => R13_H2_QBF_H1_Full.evalCNF_unary blocks.flatten input))
    ([1, 1] : List ℕ).length _
  rw [rawTruth_iff_alternating [1, 1] _ _ hwidth]
  intro h
  obtain ⟨u, hu, huv⟩ := h
  have hfalse := huv [false] rfl
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hu
  cases a <;> contradiction

end FixedWidthQBF
