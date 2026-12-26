import MatrixToolkit

/-! Verified polynomial length arithmetic from the R13 closure work. -/

namespace R13_H1_Guard1

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

lemma bitEncode_list_bool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp; omega

lemma bitEncode_list_bool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

lemma bitEncode_list_bool_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_replicate_false (n : ℕ) :
    bitEncode (List.replicate n false) = (List.replicate n [true, false, false]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, bitEncode_list_bool_cons, ih]

/- ### `isPolyTime_unary_const` -/

inductive ConstRepLbl | drain | emit
  deriving DecidableEq

instance : Fintype ConstRepLbl :=
  ⟨⟨[ConstRepLbl.drain, ConstRepLbl.emit], by decide⟩, fun x => by cases x <;> decide⟩

abbrev constRepσ (c : ℕ) := Fin (c + 1) × Bool

def constRepM (c : ℕ) : ConstRepLbl → TM2.Stmt (fun _ : Bool => Bool) ConstRepLbl (constRepσ c)
  | .drain =>
    .pop false (fun v o => (v.1, o.isSome)) <|
    .branch (fun v => v.2)
      (.goto fun _ => .drain)
      (.load (fun _ => (⟨c, Nat.lt_succ_self c⟩, false)) <| .goto fun _ => .emit)
  | .emit =>
    .branch (fun v => v.1.val == 0)
      (.load (fun _ => (⟨0, Nat.zero_lt_succ c⟩, false)) .halt)
      (.push true (fun _ => false) <|
       .push true (fun _ => false) <|
       .push true (fun _ => true) <|
       .load (fun v => (⟨v.1.val - 1, by omega⟩, false)) <|
       .goto fun _ => .emit)

def constRepTM (c : ℕ) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := ConstRepLbl
  main := .drain
  σ := constRepσ c
  initialState := (⟨0, Nat.zero_lt_succ c⟩, false)
  m := constRepM c

private lemma constRep_drain (c : ℕ) (k : Fin (c + 1)) (hm : Bool) (xs out : List Bool) :
    (flip bind (TM2.step (constRepM c)))^[xs.length + 1]
      (some ⟨some .drain, (k, hm), fun b : Bool => if b = true then out else xs⟩) =
    some ⟨some .emit, (⟨c, Nat.lt_succ_self c⟩, false), fun b : Bool => if b = true then out else []⟩ := by
  induction xs generalizing k hm with
  | nil =>
    change some (TM2.stepAux (constRepM c .drain) (k, hm)
      (fun b : Bool => if b = true then out else [])) = _
    have hstk : Function.update (fun b : Bool => if b = true then out else []) false [] =
        fun b : Bool => if b = true then out else [] := by funext b; cases b <;> rfl
    simp [constRepM, TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (constRepM c)))^[1]
        (some ⟨some .drain, (k, hm), fun b : Bool => if b = true then out else (a :: as)⟩) =
        some ⟨some .drain, (k, true), fun b : Bool => if b = true then out else as⟩ := by
      change some (TM2.stepAux (constRepM c .drain) (k, hm)
        (fun b : Bool => if b = true then out else (a :: as))) = _
      have hstk : Function.update (fun b : Bool => if b = true then out else a :: as) false as =
          fun b : Bool => if b = true then out else as := by funext b; cases b <;> rfl
      simp [constRepM, TM2.stepAux]; exact hstk
    rw [hstep]
    exact ih k true

private lemma constRep_emit (c : ℕ) (n : ℕ) (hn : n ≤ c) (hm : Bool) (out : List Bool) :
    (flip bind (TM2.step (constRepM c)))^[n + 1]
      (some ⟨some .emit, (⟨n, Nat.lt_succ_of_le hn⟩, hm), fun b : Bool => if b = true then out else []⟩) =
    some ⟨none, (⟨0, Nat.zero_lt_succ c⟩, false),
      fun b : Bool => if b = true then bitEncode (List.replicate n false) ++ out else []⟩ := by
  induction n generalizing hm out with
  | zero =>
    change some (TM2.stepAux (constRepM c .emit) (⟨0, Nat.zero_lt_succ c⟩, hm)
      (fun b : Bool => if b = true then out else [])) = _
    simp [constRepM, TM2.stepAux, bitEncode_list_bool_nil]
  | succ n ih =>
    rw [show (n + 1) + 1 = (n + 1) + 1 from rfl, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (constRepM c)))^[1]
        (some ⟨some .emit, (⟨n + 1, Nat.lt_succ_of_le hn⟩, hm),
          fun b : Bool => if b = true then out else []⟩) =
        some ⟨some .emit, (⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩, false),
          fun b : Bool => if b = true then true :: false :: false :: out else []⟩ := by
      change some (TM2.stepAux (constRepM c .emit) (⟨n + 1, Nat.lt_succ_of_le hn⟩, hm)
        (fun b : Bool => if b = true then out else [])) = _
      have hstk : Function.update (fun b : Bool => if b = true then out else [])
          true (true :: false :: false :: out) =
          fun b : Bool => if b = true then true :: false :: false :: out else [] := by
        funext b; cases b <;> rfl
      simp [constRepM, TM2.stepAux]; exact hstk
    rw [hstep]
    have h := ih (Nat.le_of_succ_le hn) false (true :: false :: false :: out)
    have hbe : bitEncode (List.replicate (n + 1) false) ++ out =
        bitEncode (List.replicate n false) ++ (true :: false :: false :: out) := by
      rw [List.replicate_succ']
      have happ : ∀ l₁ l₂ : List Bool, bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
        intro l₁ l₂; induction l₁ with | nil => rfl | cons x xs ihx => simp [bitEncode_list_bool_cons, ihx]
      rw [happ, List.append_assoc]; rfl
    rw [hbe]
    exact h

theorem isPolyTime_unary_const (c : ℕ) :
    IsPolyTime (fun _ : List Bool => List.replicate c false) := by
  refine ⟨{
    tm := constRepTM c
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C (c + 2)
    outputsFun := fun u => by
      have h_exists : ∃ steps,
          (flip bind (constRepTM c).step)^[steps]
            (some (initList (constRepTM c) (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList (constRepTM c))
              (some (List.map (Equiv.refl Bool).invFun (bitEncode (List.replicate c false)))) ∧
          steps ≤ (Polynomial.X + Polynomial.C (c + 2)).eval
            (BitstringEncoding.toEncoding.encode u).length := by
        have hd := constRep_drain c ⟨0, Nat.zero_lt_succ c⟩ false (bitEncode u) []
        have he := constRep_emit c c (le_refl c) false []
        simp only [List.append_nil] at he
        have hall : (flip bind (TM2.step (constRepM c)))^[((bitEncode u).length + 1) + (c + 1)]
            (some ⟨some .drain, (⟨0, Nat.zero_lt_succ c⟩, false),
              fun b : Bool => if b = true then [] else bitEncode u⟩) =
            some ⟨none, (⟨0, Nat.zero_lt_succ c⟩, false),
              fun b : Bool => if b = true then bitEncode (List.replicate c false) else []⟩ := by
          rw [Nat.add_comm ((bitEncode u).length + 1) (c + 1), Function.iterate_add_apply, hd, he]
        have hinit : initList (constRepTM c) (bitEncode u) =
            ⟨some .drain, (⟨0, Nat.zero_lt_succ c⟩, false),
              fun b : Bool => if b = true then [] else bitEncode u⟩ := by
          unfold initList; dsimp [constRepTM]; congr 1; funext b; cases b <;> rfl
        have hhalt : haltList (constRepTM c) (bitEncode (List.replicate c false)) =
            ⟨none, (⟨0, Nat.zero_lt_succ c⟩, false),
              fun b : Bool => if b = true then bitEncode (List.replicate c false) else []⟩ := by
          unfold haltList; dsimp [constRepTM]; congr 1
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        let N := (bitEncode u).length + 1 + (c + 1)
        refine ⟨N, ?_, ?_⟩
        · have hgoal : (flip bind (constRepTM c).step)^[N]
              (some (initList (constRepTM c) (bitEncode u))) =
              some (haltList (constRepTM c) (bitEncode (List.replicate c false))) := by
            rw [hinit, hhalt]; exact hall
          have h' : (flip bind (constRepTM c).step)^[N]
              (some (initList (constRepTM c) (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
              Option.map (haltList (constRepTM c))
                (some (List.map (Equiv.refl Bool).invFun (bitEncode (List.replicate c false)))) := by
            erw [hmap_id, hmap_id]; exact hgoal
          exact h'
        · simp only [N, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, bitEncode]
          omega
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

/- ### `unary_eval` by `Polynomial.induction_on` -/

theorem unary_eval_of_add_mul
    (hAdd : ∀ {f g : List Bool → List Bool}, IsPolyTime f → IsPolyTime g → IsPolyTime (fun u => f u ++ g u))
    (hMul : ∀ {f g : List Bool → List Bool}, IsPolyTime f → IsPolyTime g →
      IsPolyTime (fun u => List.replicate ((f u).length * (g u).length) false))
    (p : Polynomial ℕ) :
    ∃ h : List Bool → List Bool, IsPolyTime h ∧ ∀ u : List Bool, (h u).length = p.eval u.length := by
  induction p using Polynomial.induction_on with
  | C a =>
    exact ⟨fun _ => List.replicate a false, isPolyTime_unary_const a, fun _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨fp, hfp, hpl⟩ := hp
    obtain ⟨fq, hfq, hql⟩ := hq
    refine ⟨fun u => fp u ++ fq u, hAdd hfp hfq, fun u => ?_⟩
    simp [hpl, hql]
  | monomial n a ih =>
    obtain ⟨fn, hfn, hnl⟩ := ih
    refine ⟨fun u => List.replicate ((fn u).length * u.length) false,
      hMul hfn isPolyTime_id, fun u => ?_⟩
    simp only [List.length_replicate, hnl, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, pow_succ, mul_assoc]

/- ### `lift_guard1` reduction -/

theorem lift_guard1_of_helpers
    (hComp : ∀ {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
      {f : α → β} {g : β → γ}, IsPolyTime f → IsPolyTime g → IsPolyTime (g ∘ f))
    (hAnd : ∀ {f g : List Bool → Bool}, IsPolyTime f → IsPolyTime g → IsPolyTime (fun u => f u && g u))
    (hIsSome : IsPolyTime (fun u : List Bool => (undelimit u).isSome))
    (hFst : IsPolyTime (fun u : List Bool => match undelimit u with | none => [] | some (x, _) => x))
    (hSnd : IsPolyTime (fun u : List Bool => match undelimit u with | none => [] | some (_, w) => w))
    (hLenLe : ∀ {f g : List Bool → List Bool}, IsPolyTime f → IsPolyTime g →
      IsPolyTime (fun u => decide ((f u).length ≤ (g u).length)))
    (hEval : ∀ p : Polynomial ℕ, ∃ h : List Bool → List Bool, IsPolyTime h ∧
      ∀ u : List Bool, (h u).length = p.eval u.length)
    (p : Polynomial ℕ) {f : List Bool → List Bool} {g1 : List Bool → Bool}
    (hf : IsPolyTime f) (hg1 : IsPolyTime g1) :
    IsPolyTime (fun v : List Bool =>
      match undelimit v with
      | none => false
      | some (u, w) => g1 u && decide (w.length ≤ p.eval (f u).length)) := by
  obtain ⟨hp, hhp, hplen⟩ := hEval p
  have h := hAnd hIsSome (hAnd (hComp hFst hg1) (hLenLe hSnd (hComp (hComp hFst hf) hhp)))
  convert h using 1
  ext v
  cases hv : undelimit v with
  | none => simp [hv]
  | some q => simp [hv, hplen]

end R13_H1_Guard1
namespace R13_H1_Mul

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

private lemma bitEncode_list_bool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp; omega

private lemma bitEncode_replicate_add (m n : ℕ) :
    bitEncode (List.replicate (m + n) false) =
      bitEncode (List.replicate m false) ++ bitEncode (List.replicate n false) := by
  rw [List.replicate_add]
  induction List.replicate m false with
  | nil => rfl
  | cons x xs ih =>
    change true :: x :: false :: bitEncode (xs ++ List.replicate n false) =
      true :: x :: false :: (bitEncode xs ++ bitEncode (List.replicate n false))
    rw [ih]

private def pushBound {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushBound q
  | .peek _ _ q => pushBound q
  | .pop _ _ q => pushBound q
  | .load _ q => pushBound q
  | .branch _ q₁ q₂ => max (pushBound q₁) (pushBound q₂)
  | .goto _ => 0
  | .halt => 0

private lemma length_stepAux_le {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k₀ : K) :
    ((TM2.stepAux s v S).stk k₀).length ≤ (S k₀).length + pushBound s := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hk : k₀ = k
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek _ _ _ ih => simp only [TM2.stepAux, pushBound]; exact ih _ _
  | pop k f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k₀ = k
    · subst hk; simp only [Function.update_self] at h
      have ht : (S k₀).tail.length ≤ (S k₀).length := by cases S k₀ <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h; omega
  | load _ _ ih => simp only [TM2.stepAux, pushBound]; exact ih _ _
  | branch f _ _ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound]
    cases f v
    · simp only [cond_false]; exact le_trans (ih₂ v S) (by omega)
    · simp only [cond_true]; exact le_trans (ih₁ v S) (by omega)
  | goto _ => simp [TM2.stepAux, pushBound]
  | halt => simp [TM2.stepAux, pushBound]

private noncomputable def maxPush (tm : FinTM2) : ℕ :=
  let := tm.ΛFin
  Finset.univ.sup fun l => pushBound (tm.m l)

private lemma pushBound_le_maxPush (tm : FinTM2) (l : tm.Λ) :
    pushBound (tm.m l) ≤ maxPush tm := by
  let := tm.ΛFin
  exact Finset.le_sup (f := fun l => pushBound (tm.m l)) (Finset.mem_univ l)

private lemma length_iter_le (tm : FinTM2) (k₀ : tm.K) (cfg cfg' : TM2.Cfg tm.Γ tm.Λ tm.σ) (t : ℕ)
    (ht : (flip bind (TM2.step tm.m))^[t] (some cfg) = some cfg') :
    (cfg'.stk k₀).length ≤ (cfg.stk k₀).length + maxPush tm * t := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht; simp
  | succ t ih =>
    rcases cfg with ⟨l, v, S⟩
    rw [Function.iterate_succ_apply] at ht
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step tm.m))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step tm.m) (some ⟨none, v, S⟩) = none from rfl, this] at ht; cases ht
    | some l =>
      have h1 := ih (TM2.stepAux (tm.m l) v S) ht
      have h2 := le_trans (length_stepAux_le (tm.m l) v S k₀)
        (Nat.add_le_add_left (pushBound_le_maxPush tm l) _)
      rw [Nat.mul_succ]; dsimp only at *; omega

abbrev MulK (K₁ K₂ : Type) := Fin 4 ⊕ K₁ ⊕ K₂
abbrev MulΓ (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) : MulK K₁ K₂ → Type
  | .inl _ => Bool
  | .inr (.inl k) => Γ₁ k
  | .inr (.inr k) => Γ₂ k

/-- Labels:
- `0`: `io` → `rev`
- `1`: `rev` → `k₁₀` & `save`, goto `c1.main`
- `2`: `k₁₁` → `out1` (length = `3 * |f u|`)
- `3`: `save` → `rev`
- `4`: `rev` → `k₂₀`, goto `c2.main`
- `5`: `k₂₁` → `save` (length = `3 * |g u|`)
- `6`: outer loop: pop 3 from `out1`; if nonempty → goto `7`, else goto `9`
- `7`: inner loop: pop 3 from `save`; if nonempty → push `[true,false,false]` to `io` & 3 to `rev`, loop `7`; else goto `8`
- `8`: restore: move `rev` → `save`, goto `6`
- `9`: clear `save`, reset state, halt -/
abbrev MulΛ (Λ₁ Λ₂ : Type) := Fin 10 ⊕ Λ₁ ⊕ Λ₂
abbrev Mulσ (σ₁ σ₂ : Type) := Option Bool × σ₁ × σ₂

def mkMulStk {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    ∀ k, List (MulΓ Γ₁ Γ₂ k)
  | .inl 0 => io
  | .inl 1 => save
  | .inl 2 => rev
  | .inl 3 => out1
  | .inr (.inl k) => s₁ k
  | .inr (.inr k) => s₂ k

def mapMulLbl1 {Λ₁ Λ₂ : Type} : Option Λ₁ → Option (MulΛ Λ₁ Λ₂)
  | none => some (.inl 2)
  | some l => some (.inr (.inl l))

def mapMulLbl2 {Λ₁ Λ₂ : Type} : Option Λ₂ → Option (MulΛ Λ₁ Λ₂)
  | none => some (.inl 5)
  | some l => some (.inr (.inr l))

def liftMulStmt1 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt (MulΓ Γ₁ Γ₂) (MulΛ Λ₁ Λ₂) (Mulσ σ₁ σ₂)
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (liftMulStmt1 q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftMulStmt1 q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftMulStmt1 q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (liftMulStmt1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftMulStmt1 q₁) (liftMulStmt1 q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .goto (fun _ => .inl 2)

def liftMulStmt2 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₂ Λ₂ σ₂ → TM2.Stmt (MulΓ Γ₁ Γ₂) (MulΛ Λ₁ Λ₂) (Mulσ σ₁ σ₂)
  | .push k f q => .push (.inr (.inr k)) (fun v => f v.2.2) (liftMulStmt2 q)
  | .peek k f q => .peek (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftMulStmt2 q)
  | .pop k f q => .pop (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftMulStmt2 q)
  | .load f q => .load (fun v => (v.1, v.2.1, f v.2.2)) (liftMulStmt2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.2) (liftMulStmt2 q₁) (liftMulStmt2 q₂)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.2)))
  | .halt => .goto (fun _ => .inl 5)

lemma liftMulStmt1_stepAux {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₁ Λ₁ σ₁) (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftMulStmt1 (K₂ := K₂) (Λ₂ := Λ₂) (σ₂ := σ₂) (Γ₂ := Γ₂) s)
      (b, v₁, v₂) (mkMulStk io save rev out1 s₁ s₂) =
      let c := TM2.stepAux s v₁ s₁
      ⟨mapMulLbl1 c.l, (b, c.var, v₂), mkMulStk io save rev out1 c.stk s₂⟩ := by
  induction s generalizing v₁ s₁ with
  | push k f q ih =>
    simp only [liftMulStmt1, TM2.stepAux]
    have hupd : Function.update (mkMulStk io save rev out1 s₁ s₂) (.inr (.inl k))
        (f v₁ :: mkMulStk io save rev out1 s₁ s₂ (.inr (.inl k))) =
        mkMulStk io save rev out1 (Function.update s₁ k (f v₁ :: s₁ k)) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkMulStk, *]
        | inr _ => simp [Function.update, mkMulStk]
    rw [hupd]; exact ih _ _
  | peek _ _ _ ih => simp only [liftMulStmt1, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftMulStmt1, TM2.stepAux]
    have hupd : Function.update (mkMulStk io save rev out1 s₁ s₂) (.inr (.inl k))
        (mkMulStk io save rev out1 s₁ s₂ (.inr (.inl k))).tail =
        mkMulStk io save rev out1 (Function.update s₁ k (s₁ k).tail) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkMulStk, *]
        | inr _ => simp [Function.update, mkMulStk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [liftMulStmt1, TM2.stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [liftMulStmt1, TM2.stepAux]; cases f v₁ <;> simp [ih₁, ih₂]
  | goto _ => simp [liftMulStmt1, TM2.stepAux, mapMulLbl1]
  | halt => simp [liftMulStmt1, TM2.stepAux, mapMulLbl1]

lemma liftMulStmt2_stepAux {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₂ Λ₂ σ₂) (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftMulStmt2 (K₁ := K₁) (Λ₁ := Λ₁) (σ₁ := σ₁) (Γ₁ := Γ₁) s)
      (b, v₁, v₂) (mkMulStk io save rev out1 s₁ s₂) =
      let c := TM2.stepAux s v₂ s₂
      ⟨mapMulLbl2 c.l, (b, v₁, c.var), mkMulStk io save rev out1 s₁ c.stk⟩ := by
  induction s generalizing v₂ s₂ with
  | push k f q ih =>
    simp only [liftMulStmt2, TM2.stepAux]
    have hupd : Function.update (mkMulStk io save rev out1 s₁ s₂) (.inr (.inr k))
        (f v₂ :: mkMulStk io save rev out1 s₁ s₂ (.inr (.inr k))) =
        mkMulStk io save rev out1 s₁ (Function.update s₂ k (f v₂ :: s₂ k)) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkMulStk]
        | inr k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkMulStk, *]
    rw [hupd]; exact ih _ _
  | peek _ _ _ ih => simp only [liftMulStmt2, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftMulStmt2, TM2.stepAux]
    have hupd : Function.update (mkMulStk io save rev out1 s₁ s₂) (.inr (.inr k))
        (mkMulStk io save rev out1 s₁ s₂ (.inr (.inr k))).tail =
        mkMulStk io save rev out1 s₁ (Function.update s₂ k (s₂ k).tail) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkMulStk]
        | inr k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkMulStk, *]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [liftMulStmt2, TM2.stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [liftMulStmt2, TM2.stepAux]; cases f v₂ <;> simp [ih₁, ih₂]
  | goto _ => simp [liftMulStmt2, TM2.stepAux, mapMulLbl2]
  | halt => simp [liftMulStmt2, TM2.stepAux, mapMulLbl2]

def mulM {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
    (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
    (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
    (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool) :
    MulΛ Λ₁ Λ₂ → TM2.Stmt (MulΓ Γ₁ Γ₂) (MulΛ Λ₁ Λ₂) (Mulσ σ₁ σ₂)
  | .inl 0 =>
    .pop (.inl 0) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 0))
      (.goto fun _ => .inl 1)
  | .inl 1 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inr (.inl k₁₀)) (fun v => eIn₁.invFun (v.1.getD false)) <|
       .push (.inl 1) (fun v => v.1.getD false) <|
       .goto fun _ => .inl 1)
      (.goto fun _ => .inr (.inl main₁))
  | .inl 2 =>
    .pop (.inr (.inl k₁₁)) (fun v o => (o.map eOut₁.toFun, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 3) (fun v => v.1.getD false) (.goto fun _ => .inl 2))
      (.goto fun _ => .inl 3)
  | .inl 3 =>
    .pop (.inl 1) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 3))
      (.goto fun _ => .inl 4)
  | .inl 4 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inr (.inr k₂₀)) (fun v => eIn₂.invFun (v.1.getD false)) (.goto fun _ => .inl 4))
      (.goto fun _ => .inr (.inr main₂))
  | .inl 5 =>
    .pop (.inr (.inr k₂₁)) (fun v o => (o.map eOut₂.toFun, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 1) (fun v => v.1.getD false) (.goto fun _ => .inl 5))
      (.goto fun _ => .inl 6)
  -- `6`: pop 3 from `out1`; if nonempty → goto `7`, else goto `9`
  | .inl 6 =>
    .pop (.inl 3) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.pop (.inl 3) (fun v _ => (none, v.2.1, v.2.2)) <|
       .pop (.inl 3) (fun v _ => (none, v.2.1, v.2.2)) <|
       .goto fun _ => .inl 7)
      (.goto fun _ => .inl 9)
  -- `7`: pop 3 from `save`; if nonempty → push `[true,false,false]` to `io` & 3×`false` to `rev`, loop `7`; else goto `8`
  | .inl 7 =>
    .pop (.inl 1) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.pop (.inl 1) (fun v _ => (none, v.2.1, v.2.2)) <|
       .pop (.inl 1) (fun v _ => (none, v.2.1, v.2.2)) <|
       .push (.inl 0) (fun _ => false) <|
       .push (.inl 0) (fun _ => false) <|
       .push (.inl 0) (fun _ => true) <|
       .push (.inl 2) (fun _ => false) <|
       .push (.inl 2) (fun _ => false) <|
       .push (.inl 2) (fun _ => false) <|
       .goto fun _ => .inl 7)
      (.goto fun _ => .inl 8)
  -- `8`: move `rev` → `save`, goto `6`
  | .inl 8 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 1) (fun _ => false) (.goto fun _ => .inl 8))
      (.goto fun _ => .inl 6)
  -- `9`: clear `save`, reset state, halt
  | .inl 9 =>
    .pop (.inl 1) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.goto fun _ => .inl 9)
      (.load (fun _ => (none, init₁, init₂)) .halt)
  | .inr (.inl l) => liftMulStmt1 (m₁ l)
  | .inr (.inr l) => liftMulStmt2 (m₂ l)

private lemma step_iter_add' {α : Type*} (f : α → Option α) (m n : ℕ) (a b c : α)
    (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]

section MulPhases
variable {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
variable {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
variable (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
variable (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
variable (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
variable (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool)

private abbrev MM :=
  mulM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂

private lemma mul_sim1 (b : Option Bool) (v₂ : σ₂) (io save rev out1 : List Bool)
    (s₂ : ∀ k, List (Γ₂ k)) (cfg cfg' : TM2.Cfg Γ₁ Λ₁ σ₁) (t : ℕ)
    (ht : (flip bind (TM2.step m₁))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨mapMulLbl1 cfg.l, (b, cfg.var, v₂), mkMulStk io save rev out1 cfg.stk s₂⟩) =
    some ⟨mapMulLbl1 cfg'.l, (b, cfg'.var, v₂), mkMulStk io save rev out1 cfg'.stk s₂⟩ := by
  induction t generalizing cfg with
  | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht; subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₁, s₁⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step m₁))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step m₁) (some ⟨none, v₁, s₁⟩) = none from rfl, this] at ht; cases ht
    | some l =>
      have h2 : flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂))
          (some ⟨some (.inr (.inl l)), (b, v₁, v₂), mkMulStk io save rev out1 s₁ s₂⟩) =
          some ⟨mapMulLbl1 (TM2.stepAux (m₁ l) v₁ s₁).l,
            (b, (TM2.stepAux (m₁ l) v₁ s₁).var, v₂),
            mkMulStk io save rev out1 (TM2.stepAux (m₁ l) v₁ s₁).stk s₂⟩ := by
        change some (TM2.stepAux (liftMulStmt1 (m₁ l)) (b, v₁, v₂) (mkMulStk io save rev out1 s₁ s₂)) = _
        rw [liftMulStmt1_stepAux]
      rw [show flip bind (TM2.step m₁) (some ⟨some l, v₁, s₁⟩) = some (TM2.stepAux (m₁ l) v₁ s₁) from rfl] at ht
      rw [show mapMulLbl1 (some l) = some (.inr (.inl l)) from rfl, h2]
      exact ih _ ht

private lemma mul_sim2 (b : Option Bool) (v₁ : σ₁) (io save rev out1 : List Bool)
    (s₁ : ∀ k, List (Γ₁ k)) (cfg cfg' : TM2.Cfg Γ₂ Λ₂ σ₂) (t : ℕ)
    (ht : (flip bind (TM2.step m₂))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨mapMulLbl2 cfg.l, (b, v₁, cfg.var), mkMulStk io save rev out1 s₁ cfg.stk⟩) =
    some ⟨mapMulLbl2 cfg'.l, (b, v₁, cfg'.var), mkMulStk io save rev out1 s₁ cfg'.stk⟩ := by
  induction t generalizing cfg with
  | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht; subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₂, s₂⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step m₂))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step m₂) (some ⟨none, v₂, s₂⟩) = none from rfl, this] at ht; cases ht
    | some l =>
      have h2 : flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂))
          (some ⟨some (.inr (.inr l)), (b, v₁, v₂), mkMulStk io save rev out1 s₁ s₂⟩) =
          some ⟨mapMulLbl2 (TM2.stepAux (m₂ l) v₂ s₂).l,
            (b, v₁, (TM2.stepAux (m₂ l) v₂ s₂).var),
            mkMulStk io save rev out1 s₁ (TM2.stepAux (m₂ l) v₂ s₂).stk⟩ := by
        change some (TM2.stepAux (liftMulStmt2 (m₂ l)) (b, v₁, v₂) (mkMulStk io save rev out1 s₁ s₂)) = _
        rw [liftMulStmt2_stepAux]
      rw [show flip bind (TM2.step m₂) (some ⟨some l, v₂, s₂⟩) = some (TM2.stepAux (m₂ l) v₂ s₂) from rfl] at ht
      rw [show mapMulLbl2 (some l) = some (.inr (.inr l)) from rfl, h2]
      exact ih _ ht

private lemma mul_copy0 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[io.length + 1]
      (some ⟨some (.inl 0), (b, v₁, v₂), mkMulStk io save rev out1 s₁ s₂⟩) =
    some ⟨some (.inl 1), (none, v₁, v₂), mkMulStk [] save (io.reverse ++ rev) out1 s₁ s₂⟩ := by
  induction io generalizing b rev with
  | nil =>
    change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 0))
      (b, v₁, v₂) (mkMulStk [] save rev out1 s₁ s₂)) = _
    have hstk : Function.update (mkMulStk [] save rev out1 s₁ s₂) (.inl 0)
        (mkMulStk [] save rev out1 s₁ s₂ (.inl 0)).tail = mkMulStk [] save rev out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkMulStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 0), (b, v₁, v₂), mkMulStk (a :: as) save rev out1 s₁ s₂⟩) =
        some ⟨some (.inl 0), (some a, v₁, v₂), mkMulStk as save (a :: rev) out1 s₁ s₂⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 0))
        (b, v₁, v₂) (mkMulStk (a :: as) save rev out1 s₁ s₂)) = _
      have h0 : Function.update (mkMulStk (a :: as) save rev out1 s₁ s₂) (.inl 0)
          (mkMulStk (a :: as) save rev out1 s₁ s₂ (.inl 0)).tail = mkMulStk as save rev out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h2 : Function.update (mkMulStk as save rev out1 s₁ s₂) (.inl 2) (a :: rev) =
          mkMulStk as save (a :: rev) out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, h0]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkMulStk as save rev out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 0)) (some a, v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: rev)

private lemma mul_copy1 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 1), (b, v₁, v₂), mkMulStk [] save rev out1 s₁ s₂⟩) =
    some ⟨some (.inr (.inl main₁)), (none, v₁, v₂),
      mkMulStk [] (rev.reverse ++ save) [] out1
        (Function.update s₁ k₁₀ (rev.reverse.map eIn₁.invFun ++ s₁ k₁₀)) s₂⟩ := by
  induction rev generalizing b save s₁ with
  | nil =>
    change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 1))
      (b, v₁, v₂) (mkMulStk [] save [] out1 s₁ s₂)) = _
    have hstk : Function.update (mkMulStk [] save [] out1 s₁ s₂) (.inl 2)
        (mkMulStk [] save [] out1 s₁ s₂ (.inl 2)).tail = mkMulStk [] save [] out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ (([] : List Bool).head?, v₁, v₂) (mkMulStk [] save [] out1 s₁ s₂)) = _
    simp [TM2.stepAux, Function.update_eq_self]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 1), (b, v₁, v₂), mkMulStk [] save (a :: as) out1 s₁ s₂⟩) =
        some ⟨some (.inl 1), (some a, v₁, v₂),
          mkMulStk [] (a :: save) as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 1))
        (b, v₁, v₂) (mkMulStk [] save (a :: as) out1 s₁ s₂)) = _
      have h2 : Function.update (mkMulStk [] save (a :: as) out1 s₁ s₂) (.inl 2)
          (mkMulStk [] save (a :: as) out1 s₁ s₂ (.inl 2)).tail = mkMulStk [] save as out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hk : Function.update (mkMulStk [] save as out1 s₁ s₂) (.inr (.inl k₁₀)) (eIn₁.invFun a :: s₁ k₁₀) =
          mkMulStk [] save as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂ := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl k' => by_cases h : k' = k₁₀ <;> (try subst h) <;> simp [Function.update, mkMulStk, *]
          | inr _ => simp [Function.update, mkMulStk]
      have h1 : Function.update (mkMulStk [] save as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂)
          (.inl 1) (a :: save) =
          mkMulStk [] (a :: save) as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkMulStk [] save as out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 1)) (some a, v₁, v₂) stk)) ?_
      change Function.update (Function.update (mkMulStk [] save as out1 s₁ s₂) (.inr (.inl k₁₀))
        (eIn₁.invFun a :: s₁ k₁₀)) (.inl 1) (a :: save) = _
      rw [hk, h1]
    rw [hstep]
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using
      ih (some a) (a :: save) (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀))

private lemma mul_copy2 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (l : List (Γ₁ k₁₁)) (save out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[l.length + 1]
      (some ⟨some (.inl 2), (b, v₁, v₂), mkMulStk [] save [] out1 (Function.update s₁ k₁₁ l) s₂⟩) =
    some ⟨some (.inl 3), (none, v₁, v₂),
      mkMulStk [] save [] ((l.map eOut₁.toFun).reverse ++ out1) (Function.update s₁ k₁₁ []) s₂⟩ := by
  induction l generalizing b out1 with
  | nil =>
    change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 2))
      (b, v₁, v₂) (mkMulStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂)) = _
    have hstk : Function.update (mkMulStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂) (.inr (.inl k₁₁))
        (mkMulStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂ (.inr (.inl k₁₁))).tail =
        mkMulStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' => by_cases h : k' = k₁₁ <;> (try subst h) <;> simp [Function.update, mkMulStk, *]
        | inr _ => simp [Function.update, mkMulStk]
    dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, hstk]
    simp only [mkMulStk, Function.update_self]
    change some (TM2.stepAux _ (([] : List (Γ₁ k₁₁)).head?.map eOut₁.toFun, v₁, v₂)
      (mkMulStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂)) = _
    simp [TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 2), (b, v₁, v₂), mkMulStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂⟩) =
        some ⟨some (.inl 2), (some (eOut₁.toFun a), v₁, v₂),
          mkMulStk [] save [] (eOut₁.toFun a :: out1) (Function.update s₁ k₁₁ as) s₂⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 2))
        (b, v₁, v₂) (mkMulStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂)) = _
      have hk : Function.update (mkMulStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂) (.inr (.inl k₁₁))
          (mkMulStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂ (.inr (.inl k₁₁))).tail =
          mkMulStk [] save [] out1 (Function.update s₁ k₁₁ as) s₂ := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl k' => by_cases h : k' = k₁₁ <;> (try subst h) <;> simp [Function.update, mkMulStk, *]
          | inr _ => simp [Function.update, mkMulStk]
      have h3 : Function.update (mkMulStk [] save [] out1 (Function.update s₁ k₁₁ as) s₂)
          (.inl 3) (eOut₁.toFun a :: out1) =
          mkMulStk [] save [] (eOut₁.toFun a :: out1) (Function.update s₁ k₁₁ as) s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, hk]
      simp only [mkMulStk, Function.update_self]
      change some (TM2.stepAux _ ((a :: as : List (Γ₁ k₁₁)).head?.map eOut₁.toFun, v₁, v₂)
        (mkMulStk [] save [] out1 (Function.update s₁ k₁₁ as) s₂)) = _
      simp only [List.head?_cons, Option.map_some, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 2)) (some (eOut₁.toFun a), v₁, v₂) stk)) h3
    rw [hstep]; simpa [List.map_cons, List.reverse_cons] using ih (some (eOut₁.toFun a)) (eOut₁.toFun a :: out1)

private lemma mul_copy3 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[save.length + 1]
      (some ⟨some (.inl 3), (b, v₁, v₂), mkMulStk [] save rev out1 s₁ s₂⟩) =
    some ⟨some (.inl 4), (none, v₁, v₂), mkMulStk [] [] (save.reverse ++ rev) out1 s₁ s₂⟩ := by
  induction save generalizing b rev with
  | nil =>
    change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 3))
      (b, v₁, v₂) (mkMulStk [] [] rev out1 s₁ s₂)) = _
    have hstk : Function.update (mkMulStk [] [] rev out1 s₁ s₂) (.inl 1)
        (mkMulStk [] [] rev out1 s₁ s₂ (.inl 1)).tail = mkMulStk [] [] rev out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkMulStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 3), (b, v₁, v₂), mkMulStk [] (a :: as) rev out1 s₁ s₂⟩) =
        some ⟨some (.inl 3), (some a, v₁, v₂), mkMulStk [] as (a :: rev) out1 s₁ s₂⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 3))
        (b, v₁, v₂) (mkMulStk [] (a :: as) rev out1 s₁ s₂)) = _
      have h1 : Function.update (mkMulStk [] (a :: as) rev out1 s₁ s₂) (.inl 1)
          (mkMulStk [] (a :: as) rev out1 s₁ s₂ (.inl 1)).tail = mkMulStk [] as rev out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h2 : Function.update (mkMulStk [] as rev out1 s₁ s₂) (.inl 2) (a :: rev) =
          mkMulStk [] as (a :: rev) out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, h1]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkMulStk [] as rev out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 3)) (some a, v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: rev)

private lemma mul_copy4 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 4), (b, v₁, v₂), mkMulStk [] [] rev out1 s₁ s₂⟩) =
    some ⟨some (.inr (.inr main₂)), (none, v₁, v₂),
      mkMulStk [] [] [] out1 s₁ (Function.update s₂ k₂₀ (rev.reverse.map eIn₂.invFun ++ s₂ k₂₀))⟩ := by
  induction rev generalizing b s₂ with
  | nil =>
    change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 4))
      (b, v₁, v₂) (mkMulStk [] [] [] out1 s₁ s₂)) = _
    have hstk : Function.update (mkMulStk [] [] [] out1 s₁ s₂) (.inl 2)
        (mkMulStk [] [] [] out1 s₁ s₂ (.inl 2)).tail = mkMulStk [] [] [] out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ (([] : List Bool).head?, v₁, v₂) (mkMulStk [] [] [] out1 s₁ s₂)) = _
    simp [TM2.stepAux, Function.update_eq_self]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 4), (b, v₁, v₂), mkMulStk [] [] (a :: as) out1 s₁ s₂⟩) =
        some ⟨some (.inl 4), (some a, v₁, v₂),
          mkMulStk [] [] as out1 s₁ (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀))⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 4))
        (b, v₁, v₂) (mkMulStk [] [] (a :: as) out1 s₁ s₂)) = _
      have h2 : Function.update (mkMulStk [] [] (a :: as) out1 s₁ s₂) (.inl 2)
          (mkMulStk [] [] (a :: as) out1 s₁ s₂ (.inl 2)).tail = mkMulStk [] [] as out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hk : Function.update (mkMulStk [] [] as out1 s₁ s₂) (.inr (.inr k₂₀)) (eIn₂.invFun a :: s₂ k₂₀) =
          mkMulStk [] [] as out1 s₁ (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀)) := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl _ => simp [Function.update, mkMulStk]
          | inr k' => by_cases h : k' = k₂₀ <;> (try subst h) <;> simp [Function.update, mkMulStk, *]
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkMulStk [] [] as out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 4)) (some a, v₁, v₂) stk)) hk
    rw [hstep]
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using
      ih (some a) (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀))

private lemma mul_copy5 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (l : List (Γ₂ k₂₁)) (save out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[l.length + 1]
      (some ⟨some (.inl 5), (b, v₁, v₂), mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ l)⟩) =
    some ⟨some (.inl 6), (none, v₁, v₂),
      mkMulStk [] ((l.map eOut₂.toFun).reverse ++ save) [] out1 s₁ (Function.update s₂ k₂₁ [])⟩ := by
  induction l generalizing b save with
  | nil =>
    change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 5))
      (b, v₁, v₂) (mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ []))) = _
    have hstk : Function.update (mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ [])) (.inr (.inr k₂₁))
        (mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ []) (.inr (.inr k₂₁))).tail =
        mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ []) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkMulStk]
        | inr k' => by_cases h : k' = k₂₁ <;> (try subst h) <;> simp [Function.update, mkMulStk, *]
    dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, hstk]
    simp only [mkMulStk, Function.update_self]
    change some (TM2.stepAux _ (([] : List (Γ₂ k₂₁)).head?.map eOut₂.toFun, v₁, v₂)
      (mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ []))) = _
    simp [TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 5), (b, v₁, v₂), mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ (a :: as))⟩) =
        some ⟨some (.inl 5), (some (eOut₂.toFun a), v₁, v₂),
          mkMulStk [] (eOut₂.toFun a :: save) [] out1 s₁ (Function.update s₂ k₂₁ as)⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 5))
        (b, v₁, v₂) (mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ (a :: as)))) = _
      have hk : Function.update (mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ (a :: as))) (.inr (.inr k₂₁))
          (mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ (a :: as)) (.inr (.inr k₂₁))).tail =
          mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ as) := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl _ => simp [Function.update, mkMulStk]
          | inr k' => by_cases h : k' = k₂₁ <;> (try subst h) <;> simp [Function.update, mkMulStk, *]
      have h1 : Function.update (mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ as))
          (.inl 1) (eOut₂.toFun a :: save) =
          mkMulStk [] (eOut₂.toFun a :: save) [] out1 s₁ (Function.update s₂ k₂₁ as) := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, hk]
      simp only [mkMulStk, Function.update_self]
      change some (TM2.stepAux _ ((a :: as : List (Γ₂ k₂₁)).head?.map eOut₂.toFun, v₁, v₂)
        (mkMulStk [] save [] out1 s₁ (Function.update s₂ k₂₁ as))) = _
      simp only [List.head?_cons, Option.map_some, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 5)) (some (eOut₂.toFun a), v₁, v₂) stk)) h1
    rw [hstep]; simpa [List.map_cons, List.reverse_cons] using ih (some (eOut₂.toFun a)) (eOut₂.toFun a :: save)

private lemma mul_clear9 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[save.length + 1]
      (some ⟨some (.inl 9), (b, v₁, v₂), mkMulStk io save [] [] s₁ s₂⟩) =
    some ⟨none, (none, init₁, init₂), mkMulStk io [] [] [] s₁ s₂⟩ := by
  induction save generalizing b with
  | nil =>
    change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 9))
      (b, v₁, v₂) (mkMulStk io [] [] [] s₁ s₂)) = _
    have h1 : Function.update (mkMulStk io [] [] [] s₁ s₂) (.inl 1)
        (mkMulStk io [] [] [] s₁ s₂ (.inl 1)).tail = mkMulStk io [] [] [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, h1]
    simp [TM2.stepAux, mkMulStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 9), (b, v₁, v₂), mkMulStk io (a :: as) [] [] s₁ s₂⟩) =
        some ⟨some (.inl 9), (some a, v₁, v₂), mkMulStk io as [] [] s₁ s₂⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 9))
        (b, v₁, v₂) (mkMulStk io (a :: as) [] [] s₁ s₂)) = _
      have h1 : Function.update (mkMulStk io (a :: as) [] [] s₁ s₂) (.inl 1)
          (mkMulStk io (a :: as) [] [] s₁ s₂ (.inl 1)).tail = mkMulStk io as [] [] s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, h1]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkMulStk io as [] [] s₁ s₂)) = _
      simp [TM2.stepAux]
    rw [hstep]; exact ih (some a)

private lemma mul_restore8 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 8), (b, v₁, v₂), mkMulStk io save rev out1 s₁ s₂⟩) =
    some ⟨some (.inl 6), (none, v₁, v₂),
      mkMulStk io (List.replicate rev.length false ++ save) [] out1 s₁ s₂⟩ := by
  induction rev generalizing b save with
  | nil =>
    change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 8))
      (b, v₁, v₂) (mkMulStk io save [] out1 s₁ s₂)) = _
    have h2 : Function.update (mkMulStk io save [] out1 s₁ s₂) (.inl 2)
        (mkMulStk io save [] out1 s₁ s₂ (.inl 2)).tail = mkMulStk io save [] out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, h2]; simp [TM2.stepAux, mkMulStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 8), (b, v₁, v₂), mkMulStk io save (a :: as) out1 s₁ s₂⟩) =
        some ⟨some (.inl 8), (some a, v₁, v₂), mkMulStk io (false :: save) as out1 s₁ s₂⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 8))
        (b, v₁, v₂) (mkMulStk io save (a :: as) out1 s₁ s₂)) = _
      have h2 : Function.update (mkMulStk io save (a :: as) out1 s₁ s₂) (.inl 2)
          (mkMulStk io save (a :: as) out1 s₁ s₂ (.inl 2)).tail = mkMulStk io save as out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h1 : Function.update (mkMulStk io save as out1 s₁ s₂) (.inl 1) (false :: save) =
          mkMulStk io (false :: save) as out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkMulStk io save as out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 8)) (some a, v₁, v₂) stk)) h1
    rw [hstep]
    have h := ih (some a) (false :: save)
    simpa [List.replicate_succ', List.append_assoc] using h

private lemma mul_inner7 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (n : ℕ) (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k))
    (hsave : save.length = 3 * n) :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[n + 1]
      (some ⟨some (.inl 7), (b, v₁, v₂), mkMulStk io save rev out1 s₁ s₂⟩) =
    some ⟨some (.inl 8), (none, v₁, v₂),
      mkMulStk (bitEncode (List.replicate n false) ++ io) [] (List.replicate (3 * n) false ++ rev) out1 s₁ s₂⟩ := by
  induction n generalizing b io save rev with
  | zero =>
    have hs : save = [] := List.eq_nil_of_length_eq_zero (by simpa using hsave)
    subst hs
    change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 7))
      (b, v₁, v₂) (mkMulStk io [] rev out1 s₁ s₂)) = _
    have h1 : Function.update (mkMulStk io [] rev out1 s₁ s₂) (.inl 1)
        (mkMulStk io [] rev out1 s₁ s₂ (.inl 1)).tail = mkMulStk io [] rev out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, h1]
    simp [TM2.stepAux, mkMulStk, show bitEncode ([] : List Bool) = [] from rfl]
  | succ n ih =>
    rcases save with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, rest⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hsave
    all_goals try omega
    have hrest : rest.length = 3 * n := by omega
    rw [show (n + 1) + 1 = (n + 1) + 1 from rfl, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 7), (b, v₁, v₂), mkMulStk io (x1 :: x2 :: x3 :: rest) rev out1 s₁ s₂⟩) =
        some ⟨some (.inl 7), (none, v₁, v₂),
          mkMulStk (true :: false :: false :: io) rest (false :: false :: false :: rev) out1 s₁ s₂⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 7))
        (b, v₁, v₂) (mkMulStk io (x1 :: x2 :: x3 :: rest) rev out1 s₁ s₂)) = _
      have ha : Function.update (mkMulStk io (x1 :: x2 :: x3 :: rest) rev out1 s₁ s₂) (.inl 1)
          (mkMulStk io (x1 :: x2 :: x3 :: rest) rev out1 s₁ s₂ (.inl 1)).tail =
          mkMulStk io (x2 :: x3 :: rest) rev out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hb : Function.update (mkMulStk io (x2 :: x3 :: rest) rev out1 s₁ s₂) (.inl 1)
          (mkMulStk io (x2 :: x3 :: rest) rev out1 s₁ s₂ (.inl 1)).tail =
          mkMulStk io (x3 :: rest) rev out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hc : Function.update (mkMulStk io (x3 :: rest) rev out1 s₁ s₂) (.inl 1)
          (mkMulStk io (x3 :: rest) rev out1 s₁ s₂ (.inl 1)).tail =
          mkMulStk io rest rev out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hio : Function.update (Function.update (Function.update
          (mkMulStk io rest rev out1 s₁ s₂) (.inl 0) (false :: io))
          (.inl 0) (false :: false :: io))
          (.inl 0) (true :: false :: false :: io) =
          mkMulStk (true :: false :: false :: io) rest rev out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hrev : Function.update (Function.update (Function.update
          (mkMulStk (true :: false :: false :: io) rest rev out1 s₁ s₂) (.inl 2) (false :: rev))
          (.inl 2) (false :: false :: rev))
          (.inl 2) (false :: false :: false :: rev) =
          mkMulStk (true :: false :: false :: io) rest (false :: false :: false :: rev) out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, ha]
      change some (TM2.stepAux _ ((x1 :: x2 :: x3 :: rest : List Bool).head?, v₁, v₂)
        (mkMulStk io (x2 :: x3 :: rest) rev out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true,
        TM2.stepAux.eq_3, TM2.stepAux.eq_1, mkMulStk, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 7)) (none, v₁, v₂) stk)) ?_
      funext j; cases j with
      | inl i => fin_cases i <;> simp [Function.update, mkMulStk]
      | inr j => cases j <;> rfl
    rw [hstep]
    have h := ih none (true :: false :: false :: io) rest (false :: false :: false :: rev) hrest
    have hio_eq : bitEncode (List.replicate (n + 1) false) ++ io =
        bitEncode (List.replicate n false) ++ (true :: false :: false :: io) := by
      rw [bitEncode_replicate_add n 1, List.append_assoc]; rfl
    have hrev_eq : List.replicate (3 * (n + 1)) false ++ rev =
        List.replicate (3 * n) false ++ (false :: false :: false :: rev) := by
      rw [show 3 * (n + 1) = 3 * n + 3 by omega, List.replicate_add, List.append_assoc]; rfl
    rw [hio_eq, hrev_eq]; exact h

private lemma mul_outer6 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (k m : ℕ) (io save out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k))
    (hout1 : out1.length = 3 * k) (hsave : save.length = 3 * m) :
    (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[
      k * (1 + (m + 1) + (3 * m + 1)) + 1 + (3 * m + 1)]
      (some ⟨some (.inl 6), (b, v₁, v₂), mkMulStk io save [] out1 s₁ s₂⟩) =
    some ⟨none, (none, init₁, init₂),
      mkMulStk (bitEncode (List.replicate (k * m) false) ++ io) [] [] [] s₁ s₂⟩ := by
  induction k generalizing b io save out1 with
  | zero =>
    have ho : out1 = [] := List.eq_nil_of_length_eq_zero (by simpa using hout1)
    subst ho
    simp only [Nat.zero_mul, Nat.zero_add]
    have hstep : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 6), (b, v₁, v₂), mkMulStk io save [] [] s₁ s₂⟩) =
        some ⟨some (.inl 9), (none, v₁, v₂), mkMulStk io save [] [] s₁ s₂⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 6))
        (b, v₁, v₂) (mkMulStk io save [] [] s₁ s₂)) = _
      have h3 : Function.update (mkMulStk io save [] [] s₁ s₂) (.inl 3)
          (mkMulStk io save [] [] s₁ s₂ (.inl 3)).tail = mkMulStk io save [] [] s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, h3]; simp [TM2.stepAux, mkMulStk]
    have hcl := mul_clear9 k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂
      none v₁ v₂ io save s₁ s₂
    rw [hsave] at hcl
    simpa [List.nil_append, show bitEncode ([] : List Bool) = [] from rfl] using
      step_iter_add' _ 1 (3 * m + 1) _ _ _ hstep hcl
  | succ k ih =>
    rcases out1 with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, rest⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hout1
    all_goals try omega
    have hrest : rest.length = 3 * k := by omega
    have hstep6 : (flip bind (TM2.step (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 6), (b, v₁, v₂), mkMulStk io save [] (y1 :: y2 :: y3 :: rest) s₁ s₂⟩) =
        some ⟨some (.inl 7), (none, v₁, v₂), mkMulStk io save [] rest s₁ s₂⟩ := by
      change some (TM2.stepAux (MM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 6))
        (b, v₁, v₂) (mkMulStk io save [] (y1 :: y2 :: y3 :: rest) s₁ s₂)) = _
      have ha : Function.update (mkMulStk io save [] (y1 :: y2 :: y3 :: rest) s₁ s₂) (.inl 3)
          (mkMulStk io save [] (y1 :: y2 :: y3 :: rest) s₁ s₂ (.inl 3)).tail =
          mkMulStk io save [] (y2 :: y3 :: rest) s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hb : Function.update (mkMulStk io save [] (y2 :: y3 :: rest) s₁ s₂) (.inl 3)
          (mkMulStk io save [] (y2 :: y3 :: rest) s₁ s₂ (.inl 3)).tail =
          mkMulStk io save [] (y3 :: rest) s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hc : Function.update (mkMulStk io save [] (y3 :: rest) s₁ s₂) (.inl 3)
          (mkMulStk io save [] (y3 :: rest) s₁ s₂ (.inl 3)).tail =
          mkMulStk io save [] rest s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [MM, mulM]; rw [TM2.stepAux.eq_3, ha]
      change some (TM2.stepAux _ ((y1 :: y2 :: y3 :: rest : List Bool).head?, v₁, v₂)
        (mkMulStk io save [] (y2 :: y3 :: rest) s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true,
        TM2.stepAux.eq_3, hb, hc, TM2.stepAux.eq_6]
    have h7 := mul_inner7 k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂
      none v₁ v₂ m io save [] rest s₁ s₂ hsave
    simp only [List.append_nil] at h7
    have h8 := mul_restore8 k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂
      none v₁ v₂ (bitEncode (List.replicate m false) ++ io) [] (List.replicate (3 * m) false) rest s₁ s₂
    simp only [List.length_replicate, List.append_nil] at h8
    have h678 := step_iter_add' _ 1 (m + 1) _ _ _ hstep6 h7
    have h678' := step_iter_add' _ (1 + (m + 1)) (3 * m + 1) _ _ _ h678 h8
    have hrec := ih none (bitEncode (List.replicate m false) ++ io) (List.replicate (3 * m) false) rest hrest
      (List.length_replicate)
    have htot := step_iter_add' _ (1 + (m + 1) + (3 * m + 1))
      (k * (1 + (m + 1) + (3 * m + 1)) + 1 + (3 * m + 1)) _ _ _ h678' hrec
    have heq_t : (1 + (m + 1) + (3 * m + 1)) + (k * (1 + (m + 1) + (3 * m + 1)) + 1 + (3 * m + 1)) =
        (k + 1) * (1 + (m + 1) + (3 * m + 1)) + 1 + (3 * m + 1) := by ring
    have heq_io : bitEncode (List.replicate (k * m) false) ++ (bitEncode (List.replicate m false) ++ io) =
        bitEncode (List.replicate ((k + 1) * m) false) ++ io := by
      rw [← List.append_assoc, ← bitEncode_replicate_add, show k * m + m = (k + 1) * m by ring]
    rw [heq_t, heq_io] at htot
    exact htot

end MulPhases

theorem isPolyTime_unary_mul_pair {f g : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun u => List.replicate ((f u).length * (g u).length) false) := by
  rcases hf with ⟨c1⟩
  rcases hg with ⟨c2⟩
  let := c1.tm.kFin; let := c2.tm.kFin
  let := c1.tm.ΛFin; let := c2.tm.ΛFin
  let := c1.tm.σFin; let := c2.tm.σFin
  let := c1.tm.Γk₀Fin; let := c2.tm.Γk₀Fin
  let eIn₁ : c1.tm.Γ c1.tm.k₀ ≃ Bool := c1.inputAlphabet
  let eOut₁ : c1.tm.Γ c1.tm.k₁ ≃ Bool := c1.outputAlphabet
  let eIn₂ : c2.tm.Γ c2.tm.k₀ ≃ Bool := c2.inputAlphabet
  let eOut₂ : c2.tm.Γ c2.tm.k₁ ≃ Bool := c2.outputAlphabet
  let m := MM c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
    c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
  let tm : FinTM2 := {
    K := MulK c1.tm.K c2.tm.K
    k₀ := .inl 0
    k₁ := .inl 0
    Γ := MulΓ c1.tm.Γ c2.tm.Γ
    Λ := MulΛ c1.tm.Λ c2.tm.Λ
    main := .inl 0
    σ := Mulσ c1.tm.σ c2.tm.σ
    initialState := (none, c1.tm.initialState, c2.tm.initialState)
    m := m }
  let C1 := maxPush c1.tm
  let C2 := maxPush c2.tm
  let bF : Polynomial ℕ := Polynomial.X + Polynomial.C C1 * c1.time
  let bG : Polynomial ℕ := Polynomial.X + Polynomial.C C2 * c2.time
  let totalPoly : Polynomial ℕ :=
    c1.time + c2.time + bF + bG + (bF + 1) * (4 * bG + 4) + 5 * Polynomial.X + 10
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalPoly
    outputsFun := fun u => by
      have h_exists : ∃ steps,
          (flip bind tm.step)^[steps]
            (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList tm)
              (some (List.map (Equiv.refl Bool).invFun
                (bitEncode (List.replicate ((f u).length * (g u).length) false)))) ∧
          steps ≤ totalPoly.eval (BitstringEncoding.toEncoding.encode u).length := by
        obtain ⟨⟨s1, hs1⟩, hs1_le⟩ := c1.outputsFun u
        obtain ⟨⟨s2, hs2⟩, hs2_le⟩ := c2.outputsFun u
        have hlen_mpr : ∀ {α β : Type} (h : α = β) (l : List β),
            ((congrArg List h).mpr l).length = l.length := by
          rintro _ _ rfl _; rfl
        have hlen_f : (bitEncode (f u)).length ≤ (bitEncode u).length + C1 * s1 := by
          have hb := length_iter_le c1.tm c1.tm.k₁
            (initList c1.tm (List.map eIn₁.invFun (bitEncode u)))
            (haltList c1.tm (List.map eOut₁.invFun (bitEncode (f u)))) s1 hs1
          have hinit_le : ((initList c1.tm (List.map eIn₁.invFun (bitEncode u))).stk c1.tm.k₁).length ≤
              (bitEncode u).length := by
            unfold initList; dsimp only
            by_cases hk : c1.tm.k₁ = c1.tm.k₀
            · rw [dif_pos hk, hlen_mpr (congrArg c1.tm.Γ hk)]; simp
            · rw [dif_neg hk]; simp
          have hhalt_eq : ((haltList c1.tm (List.map eOut₁.invFun (bitEncode (f u)))).stk c1.tm.k₁).length =
              (bitEncode (f u)).length := by unfold haltList; dsimp only; simp
          rw [hhalt_eq] at hb; exact le_trans hb (Nat.add_le_add_right hinit_le _)
        have hlen_g : (bitEncode (g u)).length ≤ (bitEncode u).length + C2 * s2 := by
          have hb := length_iter_le c2.tm c2.tm.k₁
            (initList c2.tm (List.map eIn₂.invFun (bitEncode u)))
            (haltList c2.tm (List.map eOut₂.invFun (bitEncode (g u)))) s2 hs2
          have hinit_le : ((initList c2.tm (List.map eIn₂.invFun (bitEncode u))).stk c2.tm.k₁).length ≤
              (bitEncode u).length := by
            unfold initList; dsimp only
            by_cases hk : c2.tm.k₁ = c2.tm.k₀
            · rw [dif_pos hk, hlen_mpr (congrArg c2.tm.Γ hk)]; simp
            · rw [dif_neg hk]; simp
          have hhalt_eq : ((haltList c2.tm (List.map eOut₂.invFun (bitEncode (g u)))).stk c2.tm.k₁).length =
              (bitEncode (g u)).length := by unfold haltList; dsimp only; simp
          rw [hhalt_eq] at hb; exact le_trans hb (Nat.add_le_add_right hinit_le _)
        have hmap_rt : ∀ {α : Type} (e : α ≃ Bool) (l : List Bool),
            l.map (fun x => e.toFun (e.invFun x)) = l := by
          intro α e l; induction l with | nil => rfl | cons _ _ _ => simp [e.apply_symm_apply]
        have hupd_eq : ∀ {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) (l : List (Γ k)),
            (fun k' : K => if h : k' = k then cast (by rw [h]) l else []) =
            Function.update (fun _ => []) k l := by
          intro K _ Γ k l; funext k'; by_cases h : k' = k
          · subst h; simp [Function.update]
          · simp [Function.update, h]
        have h0 := mul_copy0 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode u) [] [] [] (fun _ => []) (fun _ => [])
        simp only [List.append_nil] at h0
        have h1 := mul_copy1 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState [] (bitEncode u).reverse [] (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h1
        have hsim1 := mul_sim1 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c2.tm.initialState [] (bitEncode u) [] [] (fun _ => [])
          (initList c1.tm (List.map eIn₁.invFun (bitEncode u)))
          (haltList c1.tm (List.map eOut₁.invFun (bitEncode (f u)))) s1 hs1
        have h2 := mul_copy2 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (List.map eOut₁.invFun (bitEncode (f u)))
          (bitEncode u) [] (fun _ => []) (fun _ => [])
        simp only [List.append_nil, List.length_map, List.map_map,
          Function.comp_def, hmap_rt, Function.update_eq_self] at h2
        have h3 := mul_copy3 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode u) [] (bitEncode (f u)).reverse
          (fun _ => []) (fun _ => [])
        simp only [List.append_nil] at h3
        have h4 := mul_copy4 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode u).reverse (bitEncode (f u)).reverse
          (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
        have hsim2 := mul_sim2 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState [] [] [] (bitEncode (f u)).reverse (fun _ => [])
          (initList c2.tm (List.map eIn₂.invFun (bitEncode u)))
          (haltList c2.tm (List.map eOut₂.invFun (bitEncode (g u)))) s2 hs2
        have h5 := mul_copy5 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (List.map eOut₂.invFun (bitEncode (g u)))
          [] (bitEncode (f u)).reverse (fun _ => []) (fun _ => [])
        simp only [List.append_nil, List.length_map, List.map_map,
          Function.comp_def, hmap_rt, Function.update_eq_self] at h5
        have h6 := mul_outer6 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (f u).length (g u).length
          [] (bitEncode (g u)).reverse (bitEncode (f u)).reverse (fun _ => []) (fun _ => [])
          (by rw [List.length_reverse, bitEncode_list_bool_length])
          (by rw [List.length_reverse, bitEncode_list_bool_length])
        simp only [List.append_nil] at h6
        have hsim1' : (flip bind (TM2.step m))^[s1]
            (some ⟨some (.inr (.inl c1.tm.main)), (none, c1.tm.initialState, c2.tm.initialState),
              mkMulStk [] (bitEncode u) [] []
                (Function.update (fun _ => []) c1.tm.k₀ (List.map eIn₁.invFun (bitEncode u))) (fun _ => [])⟩) =
            some ⟨some (.inl 2), (none, c1.tm.initialState, c2.tm.initialState),
              mkMulStk [] (bitEncode u) [] []
                (Function.update (fun _ => []) c1.tm.k₁ (List.map eOut₁.invFun (bitEncode (f u)))) (fun _ => [])⟩ := by
          simpa [mapMulLbl1, initList, haltList, hupd_eq] using hsim1
        have hsim2' : (flip bind (TM2.step m))^[s2]
            (some ⟨some (.inr (.inr c2.tm.main)), (none, c1.tm.initialState, c2.tm.initialState),
              mkMulStk [] [] [] (bitEncode (f u)).reverse (fun _ => [])
                (Function.update (fun _ => []) c2.tm.k₀ (List.map eIn₂.invFun (bitEncode u)))⟩) =
            some ⟨some (.inl 5), (none, c1.tm.initialState, c2.tm.initialState),
              mkMulStk [] [] [] (bitEncode (f u)).reverse (fun _ => [])
                (Function.update (fun _ => []) c2.tm.k₁ (List.map eOut₂.invFun (bitEncode (g u))))⟩ := by
          simpa [mapMulLbl2, initList, haltList, hupd_eq] using hsim2
        have h_all := step_iter_add' _ _ _ _ _ _ h0 <|
          step_iter_add' _ _ _ _ _ _ h1 <|
          step_iter_add' _ _ _ _ _ _ hsim1' <|
          step_iter_add' _ _ _ _ _ _ h2 <|
          step_iter_add' _ _ _ _ _ _ h3 <|
          step_iter_add' _ _ _ _ _ _ h4 <|
          step_iter_add' _ _ _ _ _ _ hsim2' <|
          step_iter_add' _ _ _ _ _ _ h5 h6
        have hinit : initList tm (bitEncode u) =
            ⟨some (.inl 0), (none, c1.tm.initialState, c2.tm.initialState),
              mkMulStk (bitEncode u) [] [] [] (fun _ => []) (fun _ => [])⟩ := by
          unfold initList; dsimp [tm]; congr 1; funext j; cases j with
          | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have hhalt : haltList tm (bitEncode (List.replicate ((f u).length * (g u).length) false)) =
            ⟨none, (none, c1.tm.initialState, c2.tm.initialState),
              mkMulStk (bitEncode (List.replicate ((f u).length * (g u).length) false)) [] [] [] (fun _ => []) (fun _ => [])⟩ := by
          unfold haltList; dsimp [tm]; congr 1; funext j; cases j with
          | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        let N := (bitEncode u).length + 1 + ((bitEncode u).length + 1 + (s1 +
          ((bitEncode (f u)).length + 1 + ((bitEncode u).length + 1 + ((bitEncode u).length + 1 +
          (s2 + ((bitEncode (g u)).length + 1 +
          ((f u).length * (1 + ((g u).length + 1) + (3 * (g u).length + 1)) + 1 + (3 * (g u).length + 1)))))))))
        refine ⟨N, ?_, ?_⟩
        · have hgoal : (flip bind tm.step)^[N] (some (initList tm (bitEncode u))) =
              some (haltList tm (bitEncode (List.replicate ((f u).length * (g u).length) false))) := by
            rw [hinit, hhalt]; exact h_all
          have h' : (flip bind tm.step)^[N]
              (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
              Option.map (haltList tm)
                (some (List.map (Equiv.refl Bool).invFun (bitEncode (List.replicate ((f u).length * (g u).length) false)))) := by
            erw [hmap_id, hmap_id]; exact hgoal
          exact h'
        · have hs1_le' : s1 ≤ c1.time.eval (bitEncode u).length := hs1_le
          have hs2_le' : s2 ≤ c2.time.eval (bitEncode u).length := hs2_le
          have hbf_le : (bitEncode (f u)).length ≤ bF.eval (bitEncode u).length := by
            simp only [bF, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            exact le_trans hlen_f (Nat.add_le_add_left (Nat.mul_le_mul_left C1 hs1_le') _)
          have hbg_le : (bitEncode (g u)).length ≤ bG.eval (bitEncode u).length := by
            simp only [bG, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            exact le_trans hlen_g (Nat.add_le_add_left (Nat.mul_le_mul_left C2 hs2_le') _)
          have hf_le : (f u).length ≤ bF.eval (bitEncode u).length := by
            have := bitEncode_list_bool_length (f u); omega
          have hg_le : (g u).length ≤ bG.eval (bitEncode u).length := by
            have := bitEncode_list_bool_length (g u); omega
          simp only [N, totalPoly,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat,
            Polynomial.eval_X, bitEncode] at *
          nlinarith
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

end R13_H1_Mul
