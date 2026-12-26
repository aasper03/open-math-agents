import FormalConjecturesForMathlib.Computability.BitstringEncoding

namespace FixedWidthQBF

open BitstringEncoding

/-- Normalize a quantified block to its own width before passing it to the matrix. -/
def normalize (width : ℕ) (w : List Bool) : List Bool :=
  (w ++ List.replicate width false).take width

theorem normalize_length (width : ℕ) (w : List Bool) :
    (normalize width w).length = width := by
  apply List.length_take_of_le
  simp

theorem normalize_eq_of_length {width : ℕ} {w : List Bool} (h : w.length = width) :
    normalize width w = w := by
  unfold normalize
  rw [List.take_append_of_le_length h.ge, List.take_of_length_le h.le]

theorem exists_normalize_iff {width bound : ℕ} (h : width ≤ bound)
    (P : List Bool → Prop) :
    (∃ w : List Bool, w.length ≤ bound ∧ P (normalize width w)) ↔
      ∃ w : List Bool, w.length = width ∧ P w := by
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨normalize width w, normalize_length width w, hw⟩
  · rintro ⟨w, hw, hp⟩
    exact ⟨w, hw.le.trans h, by simpa only [normalize_eq_of_length hw] using hp⟩

/-- Truth under exact-width existential-complement steps. -/
def exactTruth : List ℕ → (List (List Bool) → Bool) → Prop
  | [], matrix => matrix [] = true
  | width :: widths, matrix =>
    ∃ w : List Bool, w.length = width ∧
      ¬ exactTruth widths (fun ws => matrix (w :: ws))

/-- Use witness bounds from the packed input while delivering fixed-width blocks to the matrix. -/
def packedTruth : List ℕ → List Bool → (List (List Bool) → Bool) → Prop
  | [], _, matrix => matrix [] = true
  | width :: widths, packed, matrix =>
    ∃ w : List Bool, w.length ≤ packed.length ∧
      ¬ packedTruth widths (delimit packed ++ w) (fun ws => matrix (normalize width w :: ws))

theorem packedTruth_iff_exactTruth (widths : List ℕ) (packed : List Bool)
    (matrix : List (List Bool) → Bool) (h : ∀ width ∈ widths, width ≤ packed.length) :
    packedTruth widths packed matrix ↔ exactTruth widths matrix := by
  induction widths generalizing packed matrix with
  | nil => rfl
  | cons width widths ih =>
    change (∃ w : List Bool, w.length ≤ packed.length ∧
      ¬ packedTruth widths (delimit packed ++ w) (fun ws => matrix (normalize width w :: ws))) ↔
      ∃ w : List Bool, w.length = width ∧ ¬ exactTruth widths (fun ws => matrix (w :: ws))
    have child (w : List Bool) := ih (delimit packed ++ w) (fun ws => matrix (normalize width w :: ws))
      (fun size hsize => by
        have hb := h size (List.mem_cons_of_mem width hsize)
        simp only [List.length_append, length_delimit]
        omega)
    simp only [child]
    exact exists_normalize_iff (h width List.mem_cons_self) (fun w =>
      ¬ exactTruth widths (fun ws => matrix (w :: ws)))

/-- Ordinary alternation over exact-width witness blocks. -/
def alternating : Bool → List ℕ → (List (List Bool) → Prop) → Prop
  | _, [], P => P []
  | true, width :: widths, P =>
    ∃ w : List Bool, w.length = width ∧
      alternating false widths (fun ws => P (w :: ws))
  | false, width :: widths, P =>
    ∀ w : List Bool, w.length = width →
      alternating true widths (fun ws => P (w :: ws))

theorem alternating_dual (existential : Bool) (widths : List ℕ)
    (P : List (List Bool) → Prop) :
    (¬ alternating existential widths P) ↔
      alternating (!existential) widths (fun ws => ¬ P ws) := by
  classical
  induction widths generalizing existential P with
  | nil => rfl
  | cons width widths ih =>
    cases existential <;> simp only [alternating, Bool.not_false, Bool.not_true,
      not_forall, exists_prop, not_exists, not_and, ih]

/-- One complement is introduced per quantifier in the recurrence used by the hierarchy. -/
def signedMatrix (depth : ℕ) (b : Bool) : Bool :=
  Nat.rec b (fun _ previous => !previous) depth

theorem exactTruth_iff_alternating (widths : List ℕ) (matrix : List (List Bool) → Bool) :
    exactTruth widths matrix ↔
      alternating true widths (fun ws => signedMatrix widths.length (matrix ws) = true) := by
  induction widths generalizing matrix with
  | nil => rfl
  | cons width widths ih =>
    have step (w : List Bool) :
        (¬ exactTruth widths (fun ws => matrix (w :: ws))) ↔
          alternating false widths
            (fun ws => signedMatrix (widths.length + 1) (matrix (w :: ws)) = true) := by
      rw [ih, alternating_dual]
      simp only [Bool.not_true]
      have matrix_eq : (fun ws : List (List Bool) =>
          ¬ signedMatrix widths.length (matrix (w :: ws)) = true) =
          (fun ws : List (List Bool) =>
            signedMatrix (widths.length + 1) (matrix (w :: ws)) = true) := by
        funext ws
        change (¬ signedMatrix widths.length (matrix (w :: ws)) = true) =
          ((!signedMatrix widths.length (matrix (w :: ws))) = true)
        cases signedMatrix widths.length (matrix (w :: ws)) <;> simp
      rw [matrix_eq]
    simp only [exactTruth, alternating, List.length_cons, step]

/-- Parse the most recently packed block first. Widths and returned blocks are in
reverse quantifier order. -/
def readPacked : List ℕ → List Bool → Option (List Bool × List (List Bool))
  | [], z => some (z, [])
  | width :: widths, z =>
    (undelimit z).bind fun (prior, w) =>
      (readPacked widths prior).map fun (input, blocks) => (input, normalize width w :: blocks)

def packedMatrix (reverseWidths : List ℕ) (matrix : List Bool → List (List Bool) → Bool)
    (z : List Bool) : Bool :=
  match readPacked reverseWidths z with
  | none => false
  | some (input, blocks) => matrix input blocks.reverse

/-- The hierarchy recurrence feeds raw words to the matrix through a packed input. -/
def rawTruth (base : List Bool → Bool) : ℕ → List Bool → Prop
  | 0, z => base z = true
  | n + 1, z =>
    ∃ w : List Bool, w.length ≤ z.length ∧ ¬ rawTruth base n (delimit z ++ w)

theorem rawTruth_iff_packedTruth (remaining history : List ℕ) (z x : List Bool)
    (past : List (List Bool)) (matrix : List Bool → List (List Bool) → Bool)
    (read : readPacked history z = some (x, past)) :
    rawTruth (packedMatrix (remaining.reverse ++ history) matrix) remaining.length z ↔
      packedTruth remaining z (fun future => matrix x (past.reverse ++ future)) := by
  induction remaining generalizing history z past with
  | nil => simp [rawTruth, packedTruth, packedMatrix, read]
  | cons width remaining ih =>
    have child (w : List Bool) :
        readPacked (width :: history) (delimit z ++ w) =
          some (x, normalize width w :: past) := by
      simp [readPacked, undelimit_delimit, read]
    simp only [List.length_cons, rawTruth, packedTruth]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    simp only [ih (width :: history) _ (normalize width _ :: past) (child _),
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- The packed implementation has the usual alternating semantics once each block
is normalized and the matrix polarity is chosen for the number of blocks. -/
theorem rawTruth_iff_alternating (widths : List ℕ) (x : List Bool)
    (matrix : List Bool → List (List Bool) → Bool)
    (h : ∀ width ∈ widths, width ≤ x.length) :
    rawTruth (packedMatrix widths.reverse matrix) widths.length x ↔
      alternating true widths (fun ws => signedMatrix widths.length (matrix x ws) = true) := by
  have packed := rawTruth_iff_packedTruth widths [] x x [] matrix rfl
  rw [List.append_nil] at packed
  refine packed.trans ?_
  exact (packedTruth_iff_exactTruth widths x (matrix x) h).trans
    (exactTruth_iff_alternating widths (matrix x))

end FixedWidthQBF
