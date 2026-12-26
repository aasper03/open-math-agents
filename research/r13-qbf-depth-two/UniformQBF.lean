import FixedWidthPolytime

/-! Uniform evaluation when the input declares a common width for its witness blocks. -/

namespace FixedWidthQBF

open BitstringEncoding ComplexityTheory

private def decode : ℕ → List Bool → Option (List Bool × List (List Bool))
  | 0, z => some (z, [])
  | n + 1, z =>
    (undelimit z).bind fun (prior, w) =>
      (decode n prior).map fun (x, ws) => (x, w :: ws)

private theorem decode_push (n : ℕ) (z w : List Bool) :
    decode (n + 1) (delimit z ++ w) =
      (decode n z).map fun (x, ws) => (x, w :: ws) := by
  simp [decode]

/-- Each malformed witness loses at the quantifier that produced it. The
earliest malformed block determines the terminal value. -/
private def guardMatrix (width : ℕ) :
    (List (List Bool) → Bool) → List (List Bool) → Bool
  | matrix, [] => matrix []
  | matrix, w :: ws =>
    if w.length = width then guardMatrix width (fun future => matrix (w :: future)) ws
    else signedMatrix ws.length true

private theorem signedMatrix_involutive (n : ℕ) (b : Bool) :
    signedMatrix n (signedMatrix n b) = b := by
  have comm (k : ℕ) (bit : Bool) :
      signedMatrix k (!bit) = !(signedMatrix k bit) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg Bool.not ih
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool.not (signedMatrix n (Bool.not (signedMatrix n b))) = b
    rw [comm, ih, Bool.not_not]

private def historyTruth (base : List (List Bool) → Bool) :
    ℕ → List Bool → List (List Bool) → Prop
  | 0, _, history => base history = true
  | n + 1, z, history =>
    ∃ w : List Bool, w.length ≤ z.length ∧
      ¬ historyTruth base n (delimit z ++ w) (history ++ [w])

private theorem historyTruth_prepend (n : ℕ) (z : List Bool)
    (base : List (List Bool) → Bool) (past future : List (List Bool)) :
    historyTruth base n z (past ++ future) ↔
      historyTruth (fun ws => base (past ++ ws)) n z future := by
  induction n generalizing z future with
  | zero => rfl
  | succ n ih => simp only [historyTruth, List.append_assoc, ih]

private theorem historyTruth_const (n : ℕ) (z : List Bool) (past : List (List Bool))
    (base : List (List Bool) → Bool) (b : Bool)
    (h : ∀ ws : List (List Bool), ws.length = n → base (past ++ ws) = b) :
    historyTruth base n z past ↔ signedMatrix n b = true := by
  induction n generalizing z past with
  | zero => simpa [historyTruth, signedMatrix] using congrArg (· = true) (h [] rfl)
  | succ n ih =>
    have child (w : List Bool) :
        historyTruth base n (delimit z ++ w) (past ++ [w]) ↔ signedMatrix n b = true := by
      apply ih
      intro ws hs
      simpa only [List.append_assoc, List.singleton_append] using h (w :: ws) (by simp [hs])
    simp only [historyTruth, child]
    change (∃ w : List Bool, w.length ≤ z.length ∧ ¬ signedMatrix n b = true) ↔
      Bool.not (signedMatrix n b) = true
    cases hb : signedMatrix n b with
    | false => simpa [hb] using (show ∃ w : List Bool, w.length ≤ z.length from ⟨[], by simp⟩)
    | true => simp

private theorem historyTruth_guard (n width : ℕ) (z : List Bool)
    (matrix : List (List Bool) → Bool) (hwidth : width ≤ z.length) :
    historyTruth (guardMatrix width matrix) n z [] ↔
      exactTruth (List.replicate n width) matrix := by
  induction n generalizing z matrix with
  | zero => rfl
  | succ n ih =>
    have child (w : List Bool) (hw : w.length = width) :
        historyTruth (guardMatrix width matrix) n (delimit z ++ w) [w] ↔
          exactTruth (List.replicate n width) (fun ws => matrix (w :: ws)) := by
      have shift := historyTruth_prepend n (delimit z ++ w) (guardMatrix width matrix) [w] []
      simp only [List.append_nil, List.singleton_append, guardMatrix, if_pos hw] at shift
      exact shift.trans (ih (delimit z ++ w) (fun ws => matrix (w :: ws)) (by
        simp only [List.length_append, length_delimit]
        omega))
    have bad (w : List Bool) (hw : w.length ≠ width) :
        historyTruth (guardMatrix width matrix) n (delimit z ++ w) [w] := by
      apply (historyTruth_const n (delimit z ++ w) [w] _ (signedMatrix n true) ?_).2
      · rw [signedMatrix_involutive]
      · intro ws hs
        simp [guardMatrix, hw, hs]
    change (∃ w : List Bool, w.length ≤ z.length ∧
      ¬ historyTruth (guardMatrix width matrix) n (delimit z ++ w) [w]) ↔
      ∃ w : List Bool, w.length = width ∧
        ¬ exactTruth (List.replicate n width) (fun ws => matrix (w :: ws))
    constructor
    · rintro ⟨w, _, hn⟩
      have hw : w.length = width := by
        by_contra he
        exact hn (bad w he)
      exact ⟨w, hw, fun ht => hn ((child w hw).2 ht)⟩
    · rintro ⟨w, hw, hn⟩
      exact ⟨w, hw.le.trans hwidth, fun ht => hn ((child w hw).1 ht)⟩

private def firstPart (z : List Bool) : List Bool :=
  match undelimit z with | none => [] | some (prior, _) => prior

private def secondPart (z : List Bool) : List Bool :=
  match undelimit z with | none => [] | some (_, w) => w

/-- A self-delimiting unary header supplies the common width, followed by the CNF. -/
def uniformCNF (depth : ℕ) (z : List Bool) : Bool :=
  match decode depth z with
  | none => false
  | some (x, ws) => guardMatrix (firstPart x).length
      (fun blocks => !R13_H2_QBF_H1_Full.evalCNF_unary blocks.flatten (secondPart x)) ws.reverse

private theorem uniformCNF_history (n k : ℕ) (z x : List Bool) (past : List (List Bool))
    (h : decode k z = some (x, past)) :
    rawTruth (uniformCNF (n + k)) n z ↔
      historyTruth (guardMatrix (firstPart x).length
        (fun blocks => !R13_H2_QBF_H1_Full.evalCNF_unary blocks.flatten (secondPart x))) n z past.reverse := by
  induction n generalizing k z past with
  | zero => simp [rawTruth, historyTruth, uniformCNF, h]
  | succ n ih =>
    have child (w : List Bool) :
        rawTruth (uniformCNF (n + 1 + k)) n (delimit z ++ w) ↔
          historyTruth (guardMatrix (firstPart x).length
            (fun blocks => !R13_H2_QBF_H1_Full.evalCNF_unary blocks.flatten (secondPart x)))
            n (delimit z ++ w) (past.reverse ++ [w]) := by
      rw [show n + 1 + k = n + (k + 1) by omega]
      simpa only [List.reverse_cons] using
        ih (k + 1) (delimit z ++ w) (w :: past) (by simp [decode_push, h])
    simp only [rawTruth, historyTruth, child]

/-- The uniform packed language agrees with ordinary quantified CNF after the
polarity adjustment induced by the hierarchy recurrence. -/
theorem uniformCNF_iff_alternating (n : ℕ) (x : List Bool) :
    rawTruth (uniformCNF n) n x ↔
      alternating true (List.replicate n (firstPart x).length) (fun ws =>
        signedMatrix n (!R13_H2_QBF_H1_Full.evalCNF_unary ws.flatten (secondPart x)) = true) := by
  have h := uniformCNF_history n 0 x x [] rfl
  simp only [Nat.add_zero, List.reverse_nil] at h
  have hwidth : (firstPart x).length ≤ x.length := by
    cases hx : undelimit x with
    | none => simp [firstPart, hx]
    | some pair =>
      obtain ⟨header, body⟩ := pair
      -- A parsed header is shorter than its self-delimiting input.
      have aux {u v w : List Bool} (hu : undelimit u = some (v, w)) :
          v.length ≤ u.length := by
        induction u using List.twoStepInduction generalizing v w with
        | nil => simp [undelimit] at hu
        | singleton bit =>
          cases bit <;> simp [undelimit] at hu
          simp [← hu.1]
        | cons_cons bit b rest ih _ =>
          cases bit with
          | false =>
            simp [undelimit] at hu
            rw [hu.1]
            simp
          | true =>
            cases hr : undelimit rest with
            | none => simp [undelimit, hr] at hu
            | some pair =>
              obtain ⟨payload, suffix⟩ := pair
              simp [undelimit, hr] at hu
              obtain ⟨rfl, rfl⟩ := hu
              have hp := ih hr
              simp only [List.length_cons]
              omega
      simpa [firstPart, hx] using aux hx
  refine h.trans ((historyTruth_guard n (firstPart x).length x _ hwidth).trans ?_)
  have hp := exactTruth_iff_alternating (List.replicate n (firstPart x).length)
    (fun ws => !R13_H2_QBF_H1_Full.evalCNF_unary ws.flatten (secondPart x))
  simpa only [List.length_replicate] using hp

private def reverseGuard (width : ℕ) : ℕ → Bool → List (List Bool) → Bool
  | _, b, [] => b
  | later, b, w :: ws =>
    reverseGuard width (later + 1)
      (if w.length = width then b else signedMatrix later true) ws

private theorem reverseGuard_append (width later : ℕ) (b : Bool) (a c : List (List Bool)) :
    reverseGuard width later b (a ++ c) =
      reverseGuard width (later + a.length) (reverseGuard width later b a) c := by
  induction a generalizing later b with
  | nil => simp [reverseGuard]
  | cons w ws ih =>
    simp only [List.cons_append, reverseGuard, List.length_cons, ih]
    rw [show later + 1 + ws.length = later + (ws.length + 1) by omega]

private theorem reverseGuard_eq_guardMatrix (width : ℕ) (m : List (List Bool) → Bool)
    (ws : List (List Bool)) :
    reverseGuard width 0 (m ws) ws.reverse = guardMatrix width m ws := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    rw [List.reverse_cons, reverseGuard_append]
    simp only [List.length_reverse, Nat.zero_add, reverseGuard, guardMatrix]
    split
    · exact ih (fun tail => m (w :: tail))
    · rfl

private def widthGuard (core : List Bool → List Bool) :
    ℕ → ℕ → DecisionProblem → (List Bool → List Bool) → DecisionProblem
  | 0, _, base, _ => base
  | n + 1, later, base, path =>
    widthGuard core n (later + 1)
      (fun z => if (secondPart (path z)).length = (core z).length then base z
        else signedMatrix later true)
      (firstPart ∘ path)

private theorem widthGuard_eq_reverseGuard (core : List Bool → List Bool)
    (n later : ℕ) (base : DecisionProblem) (path : List Bool → List Bool)
    (z x : List Bool) (ws : List (List Bool)) (h : decode n (path z) = some (x, ws)) :
    widthGuard core n later base path z = reverseGuard (core z).length later (base z) ws := by
  induction n generalizing later base path x ws with
  | zero =>
    simp only [decode, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    rfl
  | succ n ih =>
    cases hu : undelimit (path z) with
    | none => simp [decode, hu] at h
    | some pair =>
      obtain ⟨prior, w⟩ := pair
      cases hr : decode n prior with
      | none => simp [decode, hu, hr] at h
      | some pair =>
        obtain ⟨y, tail⟩ := pair
        simp [decode, hu, hr] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [widthGuard, ih _ _ _ _ tail (by simpa [firstPart, hu] using hr)]
        simp [reverseGuard, secondPart, hu]

private theorem unwrap_eq_decode (n : ℕ) (z : List Bool) :
    R13_H2_QBF_H1_Full.unwrapWitnesses n z =
      (decode n z).map (fun (x, ws) => (x, ws.reverse.flatten)) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change (match undelimit z with
      | none => none
      | some (prior, w) => (R13_H2_QBF_H1_Full.unwrapWitnesses n prior).map
          (fun (p : List Bool × List Bool) => (p.1, p.2 ++ w))) = _
    cases hu : undelimit z with
    | none => simp [decode, hu]
    | some pair =>
      obtain ⟨prior, w⟩ := pair
      cases hr : decode n prior <;> simp [decode, hu, hr, ih]

private theorem composePoly {B : Type} [BitstringEncoding B]
    {f : List Bool → List Bool} {g : List Bool → B} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨machineF⟩ := hf
  obtain ⟨machineG⟩ := hg
  exact TM2CompProof.comp machineF machineG

private theorem widthEqualityPoly {f g : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun z => decide ((f z).length = (g z).length)) := by
  have h := R13_H1_Binop.isPolyTime_and
    (R13_H1_Cmp.isPolyTime_len_le_pair hf hg) (R13_H1_Cmp.isPolyTime_len_le_pair hg hf)
  convert h using 1
  funext z
  simp [Nat.le_antisymm_iff]

private theorem constBoolPoly (b : Bool) : IsPolyTime (fun _ : List Bool => b) := by
  cases b with
  | false => exact R13_H1_Closures.isPolyTime_const_false
  | true => exact R13_H1_Binop.isPolyTime_not R13_H1_Closures.isPolyTime_const_false

private theorem widthGuardPoly (core : List Bool → List Bool) (hCore : IsPolyTime core)
    (n later : ℕ) (base : DecisionProblem) (path : List Bool → List Bool)
    (hBase : IsPolyTime base) (hPath : IsPolyTime path) :
    IsPolyTime (widthGuard core n later base path) := by
  induction n generalizing later base path with
  | zero => exact hBase
  | succ n ih =>
    apply ih
    · have h := R13_H1_Binop.isPolyTime_ite_bool
        (widthEqualityPoly (composePoly hPath R13_H1_Lift.isPolyTime_undelimit_snd) hCore)
        hBase (constBoolPoly (signedMatrix later true))
      convert h using 1
      funext z
      change (if (secondPart (path z)).length = (core z).length then base z
        else signedMatrix later true) =
        (if decide ((secondPart (path z)).length = (core z).length) = true then base z
          else signedMatrix later true)
      simp only [decide_eq_true_eq]
    · exact composePoly hPath R13_H1_Closures.isPolyTime_undelimit_fst

/-- A single polynomial-time matrix works for all input sizes at each depth. -/
theorem uniformCNFPoly (k : ℕ) : IsPolyTime (uniformCNF k) := by
  let core : List Bool → List Bool := fun z =>
    match R13_H2_QBF_H1_Full.unwrapWitnesses k z with | none => [] | some (x, _) => x
  let assignment : List Bool → List Bool := fun z =>
    match R13_H2_QBF_H1_Full.unwrapWitnesses k z with | none => [] | some (_, ws) => ws
  let base : DecisionProblem := fun z =>
    !R13_H2_QBF_H1_Full.evalCNF_unary (assignment z) (secondPart (core z))
  have hCore := R13_H2_QBF_H1_Full.isPolyTime_unwrap_fst k
  have hFormula := composePoly hCore R13_H1_Lift.isPolyTime_undelimit_snd
  have hPack := R13_H1_Append.isPolyTime_append_pair
    (composePoly hFormula R13_H1_Lift.isPolyTime_delimit)
    (R13_H2_QBF_H1_Full.isPolyTime_unwrap_snd k)
  have hBase : IsPolyTime base := by
    have h := R13_H1_Binop.isPolyTime_not
      (composePoly hPack R13_H2_QBF_H1_Full.isPolyTime_evalCNF_pair)
    convert h using 1
    funext z
    simp [base, core, assignment, secondPart, Function.comp_def]
    rfl
  have h := R13_H1_Binop.isPolyTime_and (R13_H2_QBF_H1_Full.isPolyTime_unwrap_isSome k)
    (widthGuardPoly (firstPart ∘ core)
      (composePoly hCore R13_H1_Closures.isPolyTime_undelimit_fst)
      k 0 base id hBase isPolyTime_id)
  convert h using 1
  funext z
  rw [unwrap_eq_decode]
  cases hd : decode k z with
  | none => simp [uniformCNF, hd]
  | some pair =>
    obtain ⟨x, ws⟩ := pair
    have hunwrap := unwrap_eq_decode k z
    rw [hd] at hunwrap
    simp only [uniformCNF, hd, Option.map_some, Option.isSome_some, Bool.true_and]
    rw [widthGuard_eq_reverseGuard (firstPart ∘ core) k 0 base id z x ws hd]
    simp only [Function.comp_apply, core, base, assignment, hunwrap, Option.map_some]
    have hr := reverseGuard_eq_guardMatrix (firstPart x).length
      (fun blocks => !R13_H2_QBF_H1_Full.evalCNF_unary blocks.flatten (secondPart x)) ws.reverse
    simpa only [List.reverse_reverse] using hr.symm

/-- Uniform membership in the same level as the number of quantified blocks. -/
theorem uniformCNF_inSigma (k : ℕ) :
    inSigma k (truthLanguage (uniformCNF k) k) :=
  rawTruth_inSigma _ (uniformCNFPoly k) k

private theorem signedMatrix_parity (n : ℕ) (b : Bool) :
    signedMatrix n b = if n % 2 = 0 then b else !b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool.not (signedMatrix n b) = _
    rw [ih]
    by_cases h : n % 2 = 0
    · have hn : (n + 1) % 2 ≠ 0 := by omega
      simp [h, hn]
    · have hn : (n + 1) % 2 = 0 := by omega
      simp [h, hn]

/-- On a well-formed input the terminal predicate is CNF at odd depth and
the negation of CNF at even depth. -/
theorem uniformCNF_on_formula (k width : ℕ) (formula : R13_H2_QBF_H1_Full.CNF) :
    rawTruth (uniformCNF k) k
        (delimit (List.replicate width false) ++ R13_H2_QBF_H1_Full.encCNF formula) ↔
      alternating true (List.replicate k width) (fun ws =>
        (if k % 2 = 0 then !R13_H2_QBF_H1_Full.evalCNF ws.flatten formula
          else R13_H2_QBF_H1_Full.evalCNF ws.flatten formula) = true) := by
  rw [uniformCNF_iff_alternating]
  simp [firstPart, secondPart, signedMatrix_parity, R13_H2_QBF_H1_Full.evalCNF_unary_encCNF]

/-- At width one, the first witness cannot decide the second block's bit. -/
theorem uniformUniversalRegression :
    ¬ rawTruth (uniformCNF 2) 2
      (delimit (List.replicate 1 false) ++ R13_H2_QBF_H1_Full.encCNF [[(1, false)]]) := by
  rw [uniformCNF_on_formula]
  rintro ⟨u, hu, huv⟩
  have hfalse := huv [false] rfl
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hu
  cases a <;> contradiction

/-- The first witness can still force a formula that accepts regardless of the
second block when its own bit is true. -/
theorem uniformExistentialRegression :
    rawTruth (uniformCNF 2) 2
      (delimit (List.replicate 1 false) ++ R13_H2_QBF_H1_Full.encCNF [[(0, false)], [(1, false)]]) := by
  rw [uniformCNF_on_formula]
  refine ⟨[true], rfl, ?_⟩
  intro w hw
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hw
  cases b <;> rfl

end FixedWidthQBF
