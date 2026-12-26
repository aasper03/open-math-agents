import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R4
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R4.H1.R1
-- Credit: @aasper03

/-!
# Reduction of `Erdos827` `R4.H1` to the two mixed-branch cases on `xy = 1`

This reduction:
1. Maps the shortest chord `a, b` and the 5 third points `T` (lying in a single
   `dir a b z = q` class and on one side of line `ab`) by a Euclidean similarity
   to the canonical rectangular hyperbola `P(t) = (t, t⁻¹)` with anchors
   `P(u), P(-u)` (`u > 0`) and all 5 third points in `{t > u} ∪ {-u < t < 0}`.
2. Proves the **`5 + 0` same-branch case** unconditionally in Lean (using the
   explicit circumcenter `P_on_circle`, the identity
   `4R² ∝ cosh(xᵢ+xⱼ) cosh(xⱼ+xₖ) cosh(xₖ+xᵢ)` with `xᵢ = log tᵢ`,
   the shortest-chord bounds `t₁² > 6`, `u t₁ > √3`, `u t₂ > √11`,
   and a kernel-verified 268-leaf Farkas/cycle certificate — no `native_decide`).
   Even the `u < 1` (`x₀ < 0`) edge case is handled cleanly by excluding
   `(m = 0 ∧ p = 0)` from the dominance check.
3. Leaves only the two mixed-branch splits in canonical 1-variable `xy = 1`
   coordinates:
   - `H1`: `4 + 1` split (4 positive `t > u`, 1 negative `-u < t < 0`).
   - `H2`: `3 + 2` split (3 positive `t > u`, 2 negative `-u < t < 0`).
-/


open Finset EuclideanGeometry Erdos827
open scoped Classical


/-!
Self-contained verified proof of the `5 + 0` same-branch case on the rectangular hyperbola
`P(t) = (t, 1/t)` with shortest chord `±P(u)` (`u > 0`).
-/

namespace Erdos827SameBranch

/-- Witness `(a, b, c, d, m)` representing `F(a, d, m) = F(b, c, m)` with `a < b < c < d`. -/
private abbrev W := Nat × Nat × Nat × Nat × Nat
private abbrev T := Nat × Nat × Nat

private def normT (i j k : Nat) : T :=
  let (a, b) := if i ≤ j then (i, j) else (j, i)
  let (b, c) := if b ≤ k then (b, k) else (k, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c)

private def validT (t : T) : Bool :=
  let (i, j, k) := t
  decide (i ≤ j ∧ j ≤ k ∧ k ≤ 5 ∧ ¬ (i = 0 ∧ j = 0))

private def dominates (w z : W) : Bool :=
  let (a, b, c, d, m) := w
  let (p, q, r, s, n) := z
  decide (¬ (m = 0 ∧ p = 0) ∧ p ≤ a ∧ b ≤ q ∧ c ≤ r ∧ s ≤ d ∧ m ≤ n)

private def okPair (u v : W) : Bool := !(dominates u v || dominates v u)

private def opts (om : Nat) : List W :=
  let sub := (List.range 6).filter (· ≠ om)
  match sub with
  | [x0, x1, x2, x3, x4] =>
    [(x1, x2, x3, x4, x0), (x0, x2, x3, x4, x1), (x0, x1, x3, x4, x2),
     (x0, x1, x2, x4, x3), (x0, x1, x2, x3, x4)]
  | _ => []

/-- Check that `ws` equals the two-sided witness list `t1 = t2` for some `w ∈ ws`. -/
private def isEqEdge (ws : List W) (t1 t2 : T) : Bool :=
  ws.any fun (a, b, c, d, m) =>
    let u := normT a d m
    let v := normT b c m
    (u == t1 && v == t2) || (u == t2 && v == t1)

/-- Check that `t1 < t2` follows from coordinate monotonicity or a witness comparison. -/
private def isStrictEdge (ws : List W) (t1 t2 : T) : Bool :=
  validT t1 && validT t2 && (
    let (i, j, k) := t1
    (normT (i+1) j k == t2 || normT i (j+1) k == t2 || normT i j (k+1) == t2) ||
    ws.any fun (a, b, c, d, m) =>
      (List.range 6).any fun r =>
        let u := normT a d r
        let v := normT b c r
        (r < m && v == t1 && u == t2) || (m < r && u == t1 && v == t2))

private def checkPath (ws : List W) (start : T) : List (T × Bool) → Bool
  | [] => false
  | [(t, st)] => (if st then isStrictEdge ws start t else isEqEdge ws start t)
  | (t, st) :: rest =>
    (if st then isStrictEdge ws start t else isEqEdge ws start t) && checkPath ws t rest

private def hasStrict : List (T × Bool) → Bool
  | [] => false
  | (_, st) :: rest => st || hasStrict rest

private def checkCycle (ws : List W) (start : T) (edges : List (T × Bool)) : Bool :=
  hasStrict edges &&
  match edges.getLast? with
  | some (last, _) => last == start && checkPath ws start edges
  | none => false

private def gapCoeff (w : W) (which : Bool) (r : Nat) : Int :=
  let (a, b, c, d, _) := w
  let inAB := decide (a ≤ r ∧ r < b)
  let inCD := decide (c ≤ r ∧ r < d)
  if !which then (if inAB then 1 else 0) - (if inCD then 1 else 0)
  else (if inCD then 3 else 0) - (if inAB then 2 else 0)

private def checkFarkas (ws : List W) (weights : List Nat) : Bool :=
  let pairs := ws.flatMap fun w => [(w, false), (w, true)]
  pairs.length == weights.length &&
  weights.any (· > 0) &&
  (List.range 5).all fun r =>
    ((pairs.zip weights).foldl (fun acc ((w, wh), wt) => acc + (wt : Int) * gapCoeff w wh r) 0) ≤ 0

private inductive Cert where
  | farkas (weights : List Nat)
  | cycle (start : T) (edges : List (T × Bool))

private def checkCert (ws : List W) : Cert → Bool
  | .farkas weights => checkFarkas ws weights
  | .cycle start edges => checkCycle ws start edges

private def survivorsFrom (idx : Nat) : Nat → List W → List (List W)
  | 0, chosen => [chosen.reverse]
  | rem + 1, chosen =>
    ((opts idx).filter (fun w => chosen.all (fun u => okPair u w))).flatMap
      (fun w => survivorsFrom (idx + 1) rem (w :: chosen))

private def survivors : List (List W) := survivorsFrom 0 6 []

private def allCerts : List Cert := [
  .farkas [0, 0, 0, 5, 3, 0, 12, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 3, 9, 2, 0, 0, 6, 0, 0, 0],
  .farkas [0, 0, 0, 2, 3, 0, 6, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 2, 3, 0, 6, 0, 0, 0, 0, 1],
  .cycle (1, 2, 4) [((0, 3, 4), true), ((0, 1, 5), false), ((1, 2, 4), false)],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 9, 0, 0, 3, 0, 2, 0, 0, 0, 3],
  .cycle (0, 3, 4) [((0, 2, 5), true), ((1, 2, 4), false), ((0, 3, 4), true)],
  .farkas [0, 0, 9, 0, 0, 3, 0, 0, 0, 2, 0, 3],
  .farkas [6, 0, 6, 0, 0, 3, 0, 1, 0, 0, 0, 2],
  .cycle (0, 4, 5) [((1, 4, 4), true), ((2, 3, 4), true), ((0, 4, 5), false)],
  .farkas [0, 0, 6, 0, 0, 1, 0, 1, 0, 0, 0, 2],
  .cycle (0, 4, 5) [((1, 3, 5), true), ((2, 3, 4), true), ((0, 4, 5), false)],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 1, 3, 0, 0, 1, 3, 0, 0, 0],
  .farkas [0, 0, 0, 1, 3, 0, 0, 1, 3, 0, 0, 0],
  .farkas [0, 0, 0, 1, 3, 0, 0, 1, 3, 0, 0, 0],
  .cycle (0, 4, 5) [((1, 4, 4), true), ((2, 3, 4), true), ((0, 4, 5), false)],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 6, 0, 3, 0, 0, 3, 0, 0, 0, 2],
  .farkas [3, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 2, 3, 1, 3, 0, 3, 0, 0, 0],
  .cycle (1, 3, 5) [((2, 3, 4), true), ((0, 4, 5), false), ((1, 3, 5), false)],
  .cycle (1, 3, 5) [((2, 3, 4), true), ((0, 4, 5), false), ((1, 3, 5), false)],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [3, 0, 0, 1, 0, 0, 0, 1, 3, 0, 3, 0],
  .farkas [9, 0, 0, 0, 0, 2, 0, 3, 9, 0, 6, 0],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 3, 0, 2, 6, 0, 0, 0, 9, 0, 0, 3],
  .farkas [0, 0, 0, 1, 1, 0, 1, 0, 2, 0, 0, 0],
  .cycle (0, 3, 4) [((0, 2, 5), true), ((1, 2, 4), false), ((0, 3, 4), true)],
  .farkas [0, 0, 6, 0, 3, 0, 0, 2, 0, 0, 0, 3],
  .farkas [3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 6, 0],
  .farkas [0, 0, 0, 6, 0, 3, 9, 0, 0, 2, 18, 0],
  .farkas [0, 0, 0, 2, 3, 0, 0, 1, 0, 0, 6, 0],
  .farkas [0, 0, 0, 1, 0, 0, 0, 1, 3, 0, 0, 0],
  .farkas [0, 0, 0, 2, 3, 0, 0, 1, 0, 0, 6, 0],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .cycle (0, 3, 4) [((0, 1, 5), true), ((1, 2, 4), false), ((0, 3, 4), true)],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 6, 0, 3, 0, 0, 3, 0, 0, 0, 2],
  .farkas [0, 0, 6, 0, 0, 1, 0, 2, 0, 0, 0, 1],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .cycle (0, 3, 5) [((1, 3, 4), true), ((2, 3, 3), true), ((0, 3, 5), true)],
  .farkas [0, 3, 9, 0, 0, 0, 0, 0, 0, 2, 0, 3],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [0, 0, 0, 2, 3, 0, 0, 1, 0, 0, 6, 0],
  .farkas [9, 2, 6, 0, 0, 3, 0, 0, 0, 0, 0, 0],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [0, 0, 3, 0, 0, 1, 3, 0, 0, 1, 0, 0],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [9, 2, 6, 0, 0, 3, 0, 0, 0, 0, 0, 0],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 3, 0, 0, 9, 0, 0, 2],
  .farkas [6, 0, 0, 0, 9, 2, 0, 3, 0, 0, 0, 0],
  .farkas [6, 0, 0, 0, 9, 2, 0, 3, 0, 0, 0, 0],
  .farkas [6, 0, 0, 0, 9, 2, 0, 3, 0, 0, 0, 0],
  .farkas [0, 0, 3, 0, 0, 1, 3, 0, 0, 1, 0, 0],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [6, 0, 9, 0, 0, 2, 9, 0, 0, 3, 0, 0],
  .farkas [0, 0, 3, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [6, 0, 9, 0, 0, 2, 9, 0, 0, 3, 0, 0],
  .farkas [12, 1, 0, 0, 3, 0, 0, 4, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 9, 0, 0, 2, 0, 3, 0, 0],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [3, 0, 3, 0, 3, 0, 0, 1, 0, 2, 3, 0],
  .farkas [6, 0, 0, 0, 9, 0, 0, 2, 0, 3, 0, 0],
  .farkas [6, 0, 0, 0, 9, 0, 0, 5, 0, 0, 0, 3],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [1, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0],
  .cycle (0, 2, 4) [((0, 1, 5), true), ((1, 2, 3), false), ((0, 2, 4), false)],
  .farkas [6, 0, 0, 0, 3, 0, 6, 0, 0, 3, 0, 2],
  .farkas [6, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 1],
  .cycle (0, 2, 4) [((0, 1, 5), true), ((1, 2, 3), false), ((0, 2, 4), true)],
  .cycle (0, 2, 4) [((0, 1, 5), true), ((1, 2, 3), false), ((0, 2, 4), true)],
  .cycle (1, 2, 4) [((0, 3, 4), true), ((0, 2, 5), false), ((1, 2, 4), false)],
  .farkas [6, 0, 0, 0, 9, 0, 0, 2, 0, 0, 0, 3],
  .farkas [3, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 1],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .cycle (0, 4, 5) [((1, 3, 5), true), ((2, 3, 4), false), ((0, 4, 5), false)],
  .farkas [6, 0, 0, 0, 0, 3, 3, 0, 0, 2, 0, 0],
  .farkas [0, 0, 9, 0, 0, 3, 0, 0, 0, 2, 0, 3],
  .farkas [6, 0, 0, 0, 0, 3, 3, 0, 0, 2, 0, 0],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [6, 0, 0, 0, 9, 2, 0, 3, 0, 0, 0, 0],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 9, 2, 0, 3, 0, 0, 0, 0],
  .farkas [6, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 1],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .cycle (0, 3, 5) [((1, 3, 4), true), ((2, 3, 3), true), ((0, 3, 5), true)],
  .farkas [6, 0, 0, 0, 9, 0, 0, 2, 0, 0, 0, 3],
  .cycle (0, 1, 4) [((1, 1, 4), true), ((1, 2, 3), true), ((0, 1, 4), true)],
  .farkas [0, 1, 0, 2, 0, 0, 3, 0, 0, 0, 6, 0],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [6, 0, 0, 0, 9, 2, 0, 3, 0, 0, 0, 0],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 6, 1, 0, 2, 3, 0, 0, 0, 0, 0],
  .farkas [0, 0, 0, 0, 0, 3, 0, 0, 9, 0, 0, 2],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 3, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 3, 0, 0, 9, 0, 0, 2],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 3, 0, 0, 1, 0, 2, 0, 0],
  .farkas [3, 0, 3, 0, 3, 1, 0, 0, 0, 2, 3, 0],
  .farkas [6, 0, 0, 0, 3, 0, 0, 1, 0, 2, 0, 0],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 2],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 9, 2, 0, 3, 0, 0, 0, 2],
  .farkas [0, 0, 3, 0, 0, 1, 3, 0, 0, 1, 0, 0],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [3, 0, 3, 0, 0, 1, 3, 0, 0, 1, 0, 1],
  .farkas [0, 0, 3, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [3, 0, 3, 0, 3, 1, 3, 0, 0, 2, 0, 0],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [3, 0, 6, 3, 6, 0, 0, 0, 0, 2, 0, 1],
  .farkas [1, 0, 2, 1, 2, 0, 1, 0, 0, 1, 0, 0],
  .farkas [1, 0, 2, 1, 2, 0, 1, 0, 0, 1, 0, 0],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 3, 9, 0, 0, 0, 0, 2, 0, 3],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 6, 3, 3, 0, 0, 0, 0, 2, 0, 1],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [2, 0, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0],
  .farkas [2, 0, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0],
  .farkas [6, 0, 0, 0, 9, 2, 0, 3, 0, 0, 0, 3],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 6, 3, 3, 0, 0, 0, 0, 2, 0, 1],
  .farkas [3, 0, 6, 3, 6, 0, 0, 0, 0, 2, 0, 1],
  .farkas [6, 0, 0, 0, 9, 2, 0, 0, 0, 3, 0, 0],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 3, 0, 0, 0, 0, 1, 0, 2, 3, 0],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 3, 0, 0, 0, 0, 2, 0, 1],
  .farkas [2, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0],
  .farkas [6, 0, 0, 0, 3, 0, 0, 2, 0, 0, 0, 3],
  .farkas [9, 2, 6, 3, 6, 0, 0, 0, 0, 0, 0, 3],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 3, 9, 0, 0, 0, 0, 2, 0, 0],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .cycle (0, 1, 5) [((1, 1, 5), true), ((1, 2, 4), true), ((0, 1, 5), true)],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [0, 0, 6, 1, 0, 2, 3, 0, 0, 0, 0, 0],
  .farkas [0, 3, 0, 0, 0, 3, 0, 0, 9, 0, 0, 2],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [0, 0, 3, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  .farkas [0, 0, 3, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 1],
  .farkas [0, 3, 0, 0, 0, 3, 0, 0, 9, 0, 0, 2],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), true)],
  .farkas [0, 0, 9, 0, 0, 2, 6, 0, 0, 3, 9, 0],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), true)],
  .farkas [6, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 2],
  .cycle (1, 2, 5) [((1, 3, 4), true), ((0, 3, 5), false), ((1, 2, 5), false)],
  .farkas [6, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 2],
  .farkas [6, 0, 0, 0, 9, 0, 0, 3, 0, 0, 0, 2],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .farkas [0, 0, 3, 0, 0, 1, 3, 0, 0, 0, 0, 1],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), true)],
  .farkas [6, 0, 0, 0, 9, 0, 0, 0, 0, 3, 0, 2],
  .farkas [1, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0],
  .farkas [1, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0],
  .farkas [0, 0, 0, 3, 9, 0, 0, 0, 0, 2, 0, 3],
  .farkas [0, 0, 0, 3, 9, 0, 0, 0, 0, 2, 0, 3],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), false)],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), false)],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 9, 0, 0, 0, 0, 3, 0, 2],
  .cycle (1, 2, 5) [((1, 3, 4), true), ((0, 4, 5), false), ((1, 2, 5), false)],
  .cycle (1, 2, 3) [((0, 2, 4), true), ((0, 1, 5), false), ((1, 2, 3), false)],
  .farkas [6, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0, 3],
  .farkas [6, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0, 3],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), false)],
  .farkas [6, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0, 3],
  .farkas [0, 0, 0, 3, 9, 0, 0, 0, 0, 2, 0, 0],
  .farkas [0, 0, 0, 3, 9, 0, 0, 0, 0, 2, 0, 0],
  .farkas [0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0, 3],
  .cycle (0, 1, 5) [((1, 1, 5), true), ((1, 2, 4), true), ((0, 1, 5), true)],
  .farkas [0, 1, 0, 2, 0, 0, 6, 0, 0, 0, 3, 0],
  .farkas [0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1],
  .farkas [0, 1, 0, 2, 3, 0, 6, 0, 0, 0, 0, 0],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 1, 6, 0, 0, 0, 0, 2, 0, 0, 0, 1],
  .farkas [0, 0, 9, 0, 0, 3, 0, 0, 0, 2, 0, 3],
  .cycle (0, 1, 5) [((0, 2, 5), true), ((1, 2, 4), false), ((0, 3, 4), true), ((0, 1, 5), false)],
  .farkas [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 3, 9, 0, 0, 3, 0, 0, 0, 2, 0, 0],
  .farkas [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 3, 9, 0, 0, 2, 0, 0],
  .farkas [6, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 2],
  .cycle (0, 4, 5) [((1, 3, 5), true), ((2, 3, 4), true), ((0, 4, 5), false)],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 9, 0, 0, 3, 0, 0, 0, 2],
  .farkas [6, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0, 3],
  .farkas [0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [6, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0, 3],
]

private def checkAll : List (List W) → List Cert → Bool
  | [], [] => true
  | ws :: wss, c :: cs => checkCert ws c && checkAll wss cs
  | _, _ => false

theorem all_certs_ok : checkAll survivors allCerts = true := by
  decide +kernel

theorem opts_disjoint_bool :
    ((List.range 6).all fun o1 =>
      (List.range 6).all fun o2 =>
        o1 == o2 || (opts o1).all fun w => !(opts o2).contains w) = true := by
  decide +kernel

theorem opts_disjoint {o1 o2 : Nat} (h1 : o1 < 6) (h2 : o2 < 6) (hne : o1 ≠ o2)
    {w : W} (hw1 : w ∈ opts o1) (hw2 : w ∈ opts o2) : False := by
  have hb := opts_disjoint_bool
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hb
  rcases hb o1 h1 o2 h2 with heq | hall
  · exact hne heq
  · have hno := hall w hw1
    have hmem : (opts o2).contains w = true := List.contains_iff_mem.mpr hw2
    rw [hmem] at hno
    exact Bool.noConfusion hno

theorem survivors_mem (ws : List W) (hws : ws.length = 6)
    (hsat : ∀ o < 6, ws.getD o (0,0,0,0,0) ∈ opts o)
    (hok : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → okPair u v = true) :
    ws ∈ survivors := by
  have step : ∀ (d : Nat) (acc : List W),
      d ≤ 6 → acc.reverse = ws.take (6 - d) →
      ws ∈ survivorsFrom (6 - d) d acc := by
    intro d
    induction d with
    | zero =>
      intro acc _ hacc
      simp only [survivorsFrom, List.mem_singleton]
      rw [hacc, show 6 - 0 = 6 by omega, show ws.take 6 = ws by rw [← hws]; simp]
    | succ d ih =>
      intro acc hd hacc
      set k := 6 - (d + 1)
      have hklt : k < 6 := by omega
      have hkeq : k + 1 = 6 - d := by omega
      simp only [survivorsFrom, List.mem_flatMap, List.mem_filter, List.all_eq_true]
      set w := ws.getD k (0,0,0,0,0)
      have hwopt : w ∈ opts k := hsat k hklt
      refine ⟨w, ⟨hwopt, ?_⟩, ?_⟩
      · intro u hu
        have hu' : u ∈ acc.reverse := by simpa using hu
        rw [hacc] at hu'
        obtain ⟨j, hjlt, hj⟩ := List.getElem_of_mem hu'
        have hjlt_k : j < k := by
          rw [List.length_take_of_le (by omega)] at hjlt
          exact hjlt
        have huj : u = ws.getD j (0,0,0,0,0) := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          simpa using hj.symm
        have hu_ws : u ∈ ws := by
          rw [huj, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hw_ws : w ∈ ws := by
          show ws.getD k (0,0,0,0,0) ∈ ws
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hne : u ≠ w := by
          intro heq
          have huopt : u ∈ opts j := huj ▸ hsat j (by omega)
          exact opts_disjoint (by omega) hklt (by omega) huopt (heq ▸ hwopt)
        exact hok u hu_ws w hw_ws hne
      · have hres := ih (w :: acc) (by omega) ?_
        · rwa [← hkeq] at hres
        · rw [← hkeq, List.reverse_cons, hacc,
            List.take_succ_eq_append_getElem (show k < ws.length by omega)]
          have hw_eq : w = ws[k]'(by omega) := List.getD_eq_getElem _ _ (by omega)
          rw [hw_eq]
  exact step 6 [] (le_refl 6) rfl

theorem checkAll_mem {wss : List (List W)} {cs : List Cert}
    (h : checkAll wss cs = true) {ws : List W} (hmem : ws ∈ wss) :
    ∃ c, checkCert ws c = true := by
  induction wss generalizing cs with
  | nil => simp at hmem
  | cons w rest ih =>
    cases cs with
    | nil => simp [checkAll] at h
    | cons c crest =>
      simp only [checkAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact ⟨c, h.1⟩
      · exact ih h.2 hrest

theorem checkPath_sound (ws : List W) (F : T → ℝ)
    (heq : ∀ t1 t2, isEqEdge ws t1 t2 = true → F t1 = F t2)
    (hlt : ∀ t1 t2, isStrictEdge ws t1 t2 = true → F t1 < F t2)
    (edges : List (T × Bool)) :
    ∀ start last, checkPath ws start edges = true →
      edges.getLast? = some (last, (edges.getLast?.map Prod.snd).getD false) →
      (if hasStrict edges then F start < F last else F start ≤ F last) := by
  induction edges with
  | nil => intro _ _ h; simp [checkPath] at h
  | cons hd rest ih =>
    rcases hd with ⟨t, st⟩
    intro start last hp hlast
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
      have ht : t = last := hlast.1
      subst ht
      simp only [checkPath, hasStrict, Bool.or_false] at hp ⊢
      cases st
      · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact le_of_eq (heq start t hp)
      · simp only [↓reduceIte] at hp ⊢
        exact hlt start t hp
    | cons hd2 rest2 =>
      simp only [checkPath, Bool.and_eq_true] at hp
      have hlast' : (hd2 :: rest2).getLast? =
          some (last, ((hd2 :: rest2).getLast?.map Prod.snd).getD false) := by
        simpa [List.getLast?_cons_cons] using hlast
      have htail := ih t last hp.2 hlast'
      have hstep : (if st then F start < F t else F start = F t) := by
        cases st
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
          exact heq start t hp.1
        · simp only [↓reduceIte] at hp ⊢
          exact hlt start t hp.1
      simp only [hasStrict]
      cases st
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hstep ⊢
        rw [hstep]; exact htail
      · simp only [↓reduceIte, Bool.true_or] at hstep ⊢
        split_ifs at htail
        · exact hstep.trans htail
        · exact hstep.trans_le htail

theorem checkCycle_sound (ws : List W) (F : T → ℝ)
    (heq : ∀ t1 t2, isEqEdge ws t1 t2 = true → F t1 = F t2)
    (hlt : ∀ t1 t2, isStrictEdge ws t1 t2 = true → F t1 < F t2)
    (start : T) (edges : List (T × Bool))
    (hc : checkCycle ws start edges = true) : False := by
  simp only [checkCycle, Bool.and_eq_true] at hc
  rcases hc with ⟨hstrict, hmatch⟩
  cases hlast : edges.getLast? with
  | none => rw [hlast] at hmatch; simp at hmatch
  | some p =>
    rcases p with ⟨last, b⟩
    rw [hlast] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    have hsound := checkPath_sound ws F heq hlt edges start last hmatch.2 (by rw [hlast]; simp)
    rw [hstrict, hmatch.1] at hsound
    simp only [↓reduceIte] at hsound
    exact lt_irrefl _ hsound

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℝ) (a0 : ℝ) :
    l.foldl (fun a x => a + f x) a0 = a0 + (l.map f).sum := by
  induction l generalizing a0 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (a0 + f x)]; ring

private lemma foldl_add_eq_sum_int {α : Type*} (l : List α) (f : α → Int) (a0 : Int) :
    l.foldl (fun a x => a + f x) a0 = a0 + (l.map f).sum := by
  induction l generalizing a0 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (a0 + f x)]; omega

theorem checkFarkas_sound (ws : List W) (weights : List Nat) (g : Nat → ℝ)
    (hg_pos : ∀ r < 5, 0 < g r)
    (hgap : ∀ w ∈ ws, ∀ wh : Bool,
      0 < (List.range 5).foldl (fun acc r => acc + (gapCoeff w wh r : ℝ) * g r) 0)
    (hc : checkFarkas ws weights = true) : False := by
  simp only [checkFarkas, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hlen, hpos_w⟩, hle⟩
  set pairs := ws.flatMap fun w => [(w, false), (w, true)]
  set z := pairs.zip weights
  have hsum_pos : 0 < (z.map fun p => (p.2 : ℝ) * ∑ r ∈ Finset.range 5, (gapCoeff p.1.1 p.1.2 r : ℝ) * g r).sum := by
    have hgap_sum : ∀ p ∈ z, 0 < ∑ r ∈ Finset.range 5, (gapCoeff p.1.1 p.1.2 r : ℝ) * g r := by
      intro p hp
      have hp1 : p.1 ∈ pairs := (List.of_mem_zip hp).1
      rcases List.mem_flatMap.mp hp1 with ⟨w, hw, hmem⟩
      have hfold := hgap w hw p.1.2
      rw [foldl_add_eq_sum, zero_add] at hfold
      have heq_f : ((List.range 5).map fun r => (gapCoeff w p.1.2 r : ℝ) * g r).sum =
          ∑ r ∈ Finset.range 5, (gapCoeff w p.1.2 r : ℝ) * g r := by
        simp [Finset.sum_range_succ, List.range_succ]; ring
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h1
      · have hw1 : p.1.1 = w := congrArg Prod.fst h1
        rw [hw1, ← heq_f]; exact hfold
      · have hw1 : p.1.1 = w := congrArg Prod.fst h1
        rw [hw1, ← heq_f]; exact hfold
    obtain ⟨wt, hwt_mem, hwt_pos⟩ := hpos_w
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hwt_mem
    have hz_len : z.length = weights.length := by simp [z, List.length_zip, hlen]
    have hpi_mem : z[i]'(by omega) ∈ z := List.getElem_mem _
    have hpi_pos : 0 < (z[i]'(by omega)).2 := by
      simp only [z, List.getElem_zip]; simpa [hget] using hwt_pos
    have hnn : ∀ x ∈ z, 0 ≤ (x.2 : ℝ) * ∑ r ∈ Finset.range 5, (gapCoeff x.1.1 x.1.2 r : ℝ) * g r :=
      fun x hx => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hgap_sum x hx))
    have hstrict : 0 < ((z[i]'(by omega)).2 : ℝ) *
        ∑ r ∈ Finset.range 5, (gapCoeff (z[i]'(by omega)).1.1 (z[i]'(by omega)).1.2 r : ℝ) * g r :=
      mul_pos (Nat.cast_pos.mpr hpi_pos) (hgap_sum _ hpi_mem)
    have hlist_pos : ∀ (l : List ((W × Bool) × Nat)) (f : (W × Bool) × Nat → ℝ),
        (∀ x ∈ l, 0 ≤ f x) → (∃ x ∈ l, 0 < f x) → 0 < (l.map f).sum := by
      intro l f h1 h2
      induction l with
      | nil => simp at h2
      | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases h2 with ⟨x, hx, hxpos⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · have hys : 0 ≤ (ys.map f).sum := List.sum_nonneg (by
            intro a ha; rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩; exact h1 b (by simp [hb]))
          linarith
        · linarith [h1 y (by simp), ih (fun b hb => h1 b (by simp [hb])) ⟨x, hxs, hxpos⟩]
    exact hlist_pos z _ hnn ⟨_, hpi_mem, hstrict⟩
  have hsum_nonpos : (z.map fun p => (p.2 : ℝ) * ∑ r ∈ Finset.range 5, (gapCoeff p.1.1 p.1.2 r : ℝ) * g r).sum ≤ 0 := by
    have hswap : (z.map fun p => (p.2 : ℝ) * ∑ r ∈ Finset.range 5, (gapCoeff p.1.1 p.1.2 r : ℝ) * g r).sum =
        ∑ r ∈ Finset.range 5, ((z.map fun p => (p.2 : Int) * gapCoeff p.1.1 p.1.2 r).sum : ℝ) * g r := by
      induction z with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, add_mul, Finset.sum_add_distrib]
        rw [Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro r _; ring
    rw [hswap]
    apply Finset.sum_nonpos
    intro r hr
    have hle_r := hle r (List.mem_range.mp hr |> List.mem_range.mpr)
    rw [foldl_add_eq_sum_int, zero_add] at hle_r
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle_r) (le_of_lt (hg_pos r (List.mem_range.mp hr)))
  linarith

theorem same_branch_combo_false (ws : List W) (F : T → ℝ) (g : Nat → ℝ)
    (hws : ws.length = 6)
    (hsat : ∀ o < 6, ws.getD o (0,0,0,0,0) ∈ opts o)
    (hok : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → okPair u v = true)
    (hg_pos : ∀ r < 5, 0 < g r)
    (hgap : ∀ w ∈ ws, ∀ wh : Bool,
      0 < (List.range 5).foldl (fun acc r => acc + (gapCoeff w wh r : ℝ) * g r) 0)
    (heq : ∀ t1 t2, isEqEdge ws t1 t2 = true → F t1 = F t2)
    (hlt : ∀ t1 t2, isStrictEdge ws t1 t2 = true → F t1 < F t2) : False := by
  have hmem := survivors_mem ws hws hsat hok
  obtain ⟨c, hc⟩ := checkAll_mem all_certs_ok hmem
  cases c with
  | farkas weights => exact checkFarkas_sound ws weights g hg_pos hgap hc
  | cycle start edges => exact checkCycle_sound ws F heq hlt start edges hc

end Erdos827SameBranch

namespace HypBridge

private noncomputable def g (s : ℝ) : ℝ := Real.log (Real.cosh s)

private noncomputable def F (x : Nat → ℝ) (i j k : Nat) : ℝ :=
  g (x i + x j) + g (x j + x k) + g (x k + x i)

private lemma hasDerivAt_g (s : ℝ) : HasDerivAt g (Real.tanh s) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have := (Real.hasDerivAt_cosh s).log hc
  rwa [← Real.tanh_eq_sinh_div_cosh] at this

private lemma hasDerivAt_tanh (s : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh s ^ 2) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc
  have hsimp : (Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s) / Real.cosh s ^ 2 =
      1 / Real.cosh s ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq s
    congr 1; nlinarith
  rw [hsimp] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => Real.tanh_eq_sinh_div_cosh t)

lemma tanh_strictMono : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_tanh s).deriv]
    positivity

lemma tanh_lt_one (s : ℝ) : Real.tanh s < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos s)]
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-s)]

lemma tanh_gt_of_exp_sq_gt {s c : ℝ} (hc : 0 < c) (h : c < Real.exp (2 * s)) :
    (c - 1) / (c + 1) < Real.tanh s := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have hp : 0 < Real.exp s := Real.exp_pos s
  have hne : Real.exp s ≠ 0 := hp.ne'
  rw [Real.exp_neg]
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  rw [he] at h
  have h1 : (Real.exp s + (Real.exp s)⁻¹) * Real.exp s = Real.exp s ^ 2 + 1 := by field_simp
  have h2 : (Real.exp s - (Real.exp s)⁻¹) * Real.exp s = Real.exp s ^ 2 - 1 := by field_simp
  have : ((c - 1) * ((Real.exp s + (Real.exp s)⁻¹) / 2)) * Real.exp s <
      (((Real.exp s - (Real.exp s)⁻¹) / 2) * (c + 1)) * Real.exp s := by
    calc ((c - 1) * ((Real.exp s + (Real.exp s)⁻¹) / 2)) * Real.exp s
        = (c - 1) * ((Real.exp s + (Real.exp s)⁻¹) * Real.exp s) / 2 := by ring
      _ = (c - 1) * (Real.exp s ^ 2 + 1) / 2 := by rw [h1]
      _ < (Real.exp s ^ 2 - 1) * (c + 1) / 2 := by nlinarith
      _ = (((Real.exp s - (Real.exp s)⁻¹) / 2) * (c + 1)) * Real.exp s := by rw [← h2]; ring
  nlinarith

private lemma g_continuous : Continuous g :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_g s).continuousAt

private lemma g_differentiable : Differentiable ℝ g :=
  fun s => (hasDerivAt_g s).differentiableAt

lemma g_strictMonoOn_pos : StrictMonoOn g (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) g_continuous.continuousOn
  intro s hs
  rw [(hasDerivAt_g s).deriv]
  have hs0 : 0 < s := by simpa [interior_Ici] using hs
  have : Real.tanh 0 < Real.tanh s := tanh_strictMono hs0
  simpa [Real.tanh_zero] using this

lemma g_monoOn_pos : MonotoneOn g (Set.Ici 0) := g_strictMonoOn_pos.monotoneOn

lemma g_diff_bounds {a b L U : ℝ} (hab : a < b)
    (hL : ∀ s ∈ Set.Icc a b, L < Real.tanh s)
    (hU : ∀ s ∈ Set.Icc a b, Real.tanh s < U) :
    L * (b - a) < g b - g a ∧ g b - g a < U * (b - a) := by
  obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope g hab
    g_continuous.continuousOn g_differentiable.differentiableOn
  rw [(hasDerivAt_g c).deriv] at hceq
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hLc := hL c ⟨hc.1.le, hc.2.le⟩
  have hUc := hU c ⟨hc.1.le, hc.2.le⟩
  constructor
  · have := mul_lt_mul_of_pos_right hLc hsub
    rwa [hceq, div_mul_cancel₀ _ hsub.ne'] at this
  · have := mul_lt_mul_of_pos_right hUc hsub
    rwa [hceq, div_mul_cancel₀ _ hsub.ne'] at this

lemma g_strict_convex_four {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hgap : b - a ≤ d - c) :
    g b + g c < g a + g d := by
  obtain ⟨ξ₁, hξ₁, hξ₁eq⟩ := exists_deriv_eq_slope g hab
    g_continuous.continuousOn g_differentiable.differentiableOn
  rw [(hasDerivAt_g ξ₁).deriv] at hξ₁eq
  have h1 : g b - g a < Real.tanh b * (b - a) := by
    have hm := mul_lt_mul_of_pos_right (tanh_strictMono hξ₁.2) (sub_pos.mpr hab)
    rwa [hξ₁eq, div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at hm
  obtain ⟨ξ₂, hξ₂, hξ₂eq⟩ := exists_deriv_eq_slope g hcd
    g_continuous.continuousOn g_differentiable.differentiableOn
  rw [(hasDerivAt_g ξ₂).deriv] at hξ₂eq
  have h2 : Real.tanh c * (d - c) < g d - g c := by
    have hm := mul_lt_mul_of_pos_right (tanh_strictMono hξ₂.1) (sub_pos.mpr hcd)
    rwa [hξ₂eq, div_mul_cancel₀ _ (sub_pos.mpr hcd).ne'] at hm
  have htc_nn : 0 ≤ Real.tanh c := by
    have := tanh_strictMono.monotone (show 0 ≤ c by linarith)
    simpa [Real.tanh_zero] using this
  have hmul1 : Real.tanh b * (b - a) ≤ Real.tanh c * (b - a) :=
    mul_le_mul_of_nonneg_right (tanh_strictMono.monotone hbc) (sub_pos.mpr hab).le
  have hmul2 : Real.tanh c * (b - a) ≤ Real.tanh c * (d - c) :=
    mul_le_mul_of_nonneg_left hgap htc_nn
  linarith

lemma shortest_chord_bounds {t0 t1 t2 : ℝ}
    (h0 : 0 < t0) (h01 : t0 < t1) (h12 : t1 < t2)
    (hd1 : 4 * (t0^2 + t0⁻¹^2) ≤ (t1 - t0)^2 + (t1⁻¹ - t0⁻¹)^2)
    (hd2 : 4 * (t0^2 + t0⁻¹^2) ≤ (t2 - t1)^2 + (t2⁻¹ - t1⁻¹)^2) :
    6 < t1^2 ∧ 3 < (t0 * t1)^2 ∧ 11 < (t0 * t2)^2 ∧ 11 < (t1 * t2)^2 := by
  have ht1 : 0 < t1 := h0.trans h01
  have ht2 : 0 < t2 := ht1.trans h12
  have hinv1 : t1⁻¹ < t0⁻¹ := inv_strictAnti₀ h0 h01
  have hinv1_pos : 0 < t1⁻¹ := inv_pos.mpr ht1
  have hinv0_pos : 0 < t0⁻¹ := inv_pos.mpr h0
  have hlt1 : (t1 - t0)^2 + (t1⁻¹ - t0⁻¹)^2 < t1^2 + t0⁻¹^2 := by nlinarith
  have ht1_lower : 4 * t0^2 + 3 * t0⁻¹^2 < t1^2 := by linarith
  have hprod0 : t0^2 * t0⁻¹^2 = 1 := by field_simp
  have ht1_6 : 6 < t1^2 := by
    nlinarith [sq_nonneg (2 * t0 - Real.sqrt 3 * t0⁻¹), Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
      sq_nonneg (4 * t0^2 - 3 * t0⁻¹^2), hprod0]
  have ht01_3 : 3 < (t0 * t1)^2 := by
    have : 4 * t0^4 + 3 < (t0 * t1)^2 := by
      have hm := mul_lt_mul_of_pos_left ht1_lower (sq_pos_of_pos h0)
      have he : t0^2 * (4 * t0^2 + 3 * t0⁻¹^2) = 4 * t0^4 + 3 := by field_simp
      linarith
    nlinarith [sq_pos_of_pos h0]
  have hgap_sq : (t2 - t1)^2 * (1 + (t1 * t2)⁻¹^2) = (t2 - t1)^2 + (t2⁻¹ - t1⁻¹)^2 := by
    field_simp; ring
  have hinv12 : (t1 * t2)⁻¹^2 < (1 : ℝ) / 36 := by
    have h36 : 36 < (t1 * t2)^2 := by
      have hsq1 : t1^2 < t2^2 := by nlinarith
      nlinarith
    rw [inv_pow, one_div]
    exact inv_strictAnti₀ (by norm_num) h36
  have hgap_lo : 4 * (t0^2 + t0⁻¹^2) < (t2 - t1)^2 * (37 / 36) := by
    have : 0 < (t2 - t1)^2 := sq_pos_of_pos (sub_pos.mpr h12)
    nlinarith
  have hu_gap : 144 / 37 < (t0 * (t2 - t1))^2 := by
    have hm := mul_lt_mul_of_pos_left hgap_lo (sq_pos_of_pos h0)
    have he : t0^2 * (4 * (t0^2 + t0⁻¹^2)) = 4 * t0^4 + 4 := by field_simp
    have : 4 < t0^2 * (t2 - t1)^2 * (37 / 36) := by nlinarith [sq_pos_of_pos h0]
    nlinarith
  have ht02_11 : 11 < (t0 * t2)^2 := by
    have h1 : Real.sqrt 3 < t0 * t1 := by
      rw [Real.sqrt_lt' (by positivity)]; exact ht01_3
    have h2 : Real.sqrt (144 / 37) < t0 * (t2 - t1) := by
      rw [Real.sqrt_lt' (by positivity)]; exact hu_gap
    have hsum : Real.sqrt 3 + Real.sqrt (144 / 37) < t0 * t2 := by linarith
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
    have : t0 * t2 < t1 * t2 := mul_lt_mul_of_pos_right h01 ht2
    nlinarith [mul_pos h0 ht2]
  exact ⟨ht1_6, ht01_3, ht02_11, ht12_11⟩

/-- Rational radius score `f(y) = y + y⁻¹` on `y = t^2`, matching `4 * R^2` up to sum. -/
private noncomputable def fRat (y : ℝ) : ℝ := y + y⁻¹

private noncomputable def FRat (y : Nat → ℝ) (i j k : Nat) : ℝ :=
  fRat (y i) + fRat (y j) + fRat (y k) + fRat (y i * y j * y k)

lemma exp_2F_eq_FRat (x : Nat → ℝ) (i j k : Nat) :
    FRat (fun r => Real.exp (2 * x r)) i j k = 8 * Real.exp (F x i j k) := by
  simp only [FRat, fRat, F, g]
  have h1 : Real.exp (g (x i + x j) + g (x j + x k) + g (x k + x i)) =
      Real.cosh (x i + x j) * Real.cosh (x j + x k) * Real.cosh (x k + x i) := by
    rw [Real.exp_add, Real.exp_add]
    simp only [g, Real.exp_log (Real.cosh_pos _)]
  change _ = 8 * Real.exp (g (x i + x j) + g (x j + x k) + g (x k + x i))
  rw [h1]
  simp only [← Real.exp_neg, ← Real.exp_add]
  simp only [Real.cosh_eq, Real.exp_neg,
    show ∀ a : ℝ, 2 * a = a + a from fun a => by ring,
    Real.exp_add]
  have hp1 : Real.exp (x i) ≠ 0 := (Real.exp_pos _).ne'
  have hp2 : Real.exp (x j) ≠ 0 := (Real.exp_pos _).ne'
  have hp3 : Real.exp (x k) ≠ 0 := (Real.exp_pos _).ne'
  field_simp; ring

lemma F_eq_iff_FRat_eq (x : Nat → ℝ) (i j k i' j' k' : Nat) :
    F x i j k = F x i' j' k' ↔
      FRat (fun r => Real.exp (2 * x r)) i j k = FRat (fun r => Real.exp (2 * x r)) i' j' k' := by
  rw [exp_2F_eq_FRat, exp_2F_eq_FRat]
  constructor
  · intro h; rw [h]
  · intro h; exact Real.exp_injective (by linarith)

lemma F_lt_iff_FRat_lt (x : Nat → ℝ) (i j k i' j' k' : Nat) :
    F x i j k < F x i' j' k' ↔
      FRat (fun r => Real.exp (2 * x r)) i j k < FRat (fun r => Real.exp (2 * x r)) i' j' k' := by
  rw [exp_2F_eq_FRat, exp_2F_eq_FRat]
  constructor
  · intro h; linarith [Real.exp_lt_exp.mpr h]
  · intro h; exact Real.exp_lt_exp.mp (by linarith)

lemma normT_third_ge (i j k : Nat) :
    i ≤ (Erdos827SameBranch.normT i j k).2.2 ∧
    j ≤ (Erdos827SameBranch.normT i j k).2.2 ∧
    k ≤ (Erdos827SameBranch.normT i j k).2.2 := by
  unfold Erdos827SameBranch.normT
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ k <;> by_cases h3 : i ≤ k <;>
    by_cases h4 : j ≤ i <;> simp [h1, h2, h3, h4] <;> omega

lemma F_symm_perm (x : Nat → ℝ) (i j k : Nat) :
    let (a, b, c) := Erdos827SameBranch.normT i j k
    F x a b c = F x i j k := by
  unfold Erdos827SameBranch.normT F
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ k <;> by_cases h3 : i ≤ k <;>
    by_cases h4 : j ≤ i <;> simp [h1, h2, h3, h4] <;> ring

lemma F_mono_step (x : Nat → ℝ)
    (hx_inc : ∀ i j, i < j → j ≤ 5 → x i < x j)
    (hpos : ∀ i j, i ≤ 5 → j ≤ 5 → ¬ (i = 0 ∧ j = 0) → 0 < x i + x j)
    {i j k : Nat} (hi : i ≤ 5) (hj : j ≤ 5) (hk : k ≤ 5)
    (hv1 : ¬ (i = 0 ∧ j = 0)) (hv2 : ¬ (j = 0 ∧ k = 0)) (hv3 : ¬ (k = 0 ∧ i = 0)) :
    (i < 5 → F x i j k < F x (i + 1) j k) ∧
    (j < 5 → F x i j k < F x i (j + 1) k) ∧
    (k < 5 → F x i j k < F x i j (k + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hi5
    have hlt := hx_inc i (i + 1) (by omega) (by omega)
    have h1 := hpos i j hi hj hv1
    have h2 := hpos k i hk hi hv3
    have ha : g (x i + x j) < g (x (i + 1) + x j) :=
      g_strictMonoOn_pos (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hb : g (x k + x i) < g (x k + x (i + 1)) :=
      g_strictMonoOn_pos (Set.mem_Ici.mpr h2.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    unfold F; linarith
  · intro hj5
    have hlt := hx_inc j (j + 1) (by omega) (by omega)
    have h1 := hpos i j hi hj hv1
    have h2 := hpos j k hj hk hv2
    have ha : g (x i + x j) < g (x i + x (j + 1)) :=
      g_strictMonoOn_pos (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hb : g (x j + x k) < g (x (j + 1) + x k) :=
      g_strictMonoOn_pos (Set.mem_Ici.mpr h2.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    unfold F; linarith
  · intro hk5
    have hlt := hx_inc k (k + 1) (by omega) (by omega)
    have h1 := hpos j k hj hk hv2
    have h2 := hpos k i hk hi hv3
    have ha : g (x j + x k) < g (x j + x (k + 1)) :=
      g_strictMonoOn_pos (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hb : g (x k + x i) < g (x (k + 1) + x i) :=
      g_strictMonoOn_pos (Set.mem_Ici.mpr h2.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    unfold F; linarith

lemma witness_gap_and_cmp (x : Nat → ℝ)
    (hx_inc : ∀ i j, i < j → j ≤ 5 → x i < x j)
    (h01 : 3 < Real.exp (2 * (x 0 + x 1)))
    (h02 : 11 < Real.exp (2 * (x 0 + x 2)))
    (h12 : 11 < Real.exp (2 * (x 1 + x 2)))
    {a b c d m : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 5) (hm : m ≤ 5)
    (hm_ne : m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d)
    (heq : F x a d m = F x b c m) :
    (x b - x a) - (x d - x c) > 0 ∧
    3 * (x d - x c) - 2 * (x b - x a) > 0 ∧
    (∀ r ≤ 5, ¬ (r = 0 ∧ a = 0) →
      (r < m → F x b c r < F x a d r) ∧ (m < r → F x a d r < F x b c r)) := by
  have hxab : x a < x b := hx_inc a b hab (by omega)
  have hxbc : x b < x c := hx_inc b c hbc (by omega)
  have hxcd : x c < x d := hx_inc c d hcd (by omega)
  have hpos_pair : ∀ p q, p ≤ 5 → q ≤ 5 → ¬ (p = 0 ∧ q = 0) → 0 < x p + x q := by
    intro p q hp hq hne
    have hge : x 0 + x 1 ≤ x p + x q := by
      by_cases hp0 : p = 0
      · have hq1 : 1 ≤ q := by omega
        have : x 1 ≤ x q := by
          rcases eq_or_lt_of_le hq1 with rfl | hlt
          · exact le_rfl
          · exact (hx_inc 1 q hlt hq).le
        rw [hp0]; linarith
      · have hp1 : 1 ≤ p := by omega
        have h1 : x 1 ≤ x p := by
          rcases eq_or_lt_of_le hp1 with rfl | hlt
          · exact le_rfl
          · exact (hx_inc 1 p hlt hp).le
        have h2 : x 0 ≤ x q := by
          rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hlt
          · exact le_rfl
          · exact (hx_inc 0 q hlt hq).le
        linarith
    have hexp : 1 < Real.exp (2 * (x 0 + x 1)) := by linarith
    have : 0 < 2 * (x 0 + x 1) := by rwa [← Real.exp_lt_exp, Real.exp_zero]
    linarith
  -- 1. B < A (i.e. x d - x c < x b - x a)
  have hBA : x d - x c < x b - x a := by
    by_contra hcon
    push Not at hcon
    have hconv : g (x b + x m) + g (x c + x m) < g (x a + x m) + g (x d + x m) :=
      g_strict_convex_four (hpos_pair a m (by omega) hm (by omega)).le
        (by linarith) (by linarith) (by linarith) (by linarith)
    have hmono : g (x b + x c) ≤ g (x a + x d) :=
      g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair b c (by omega) (by omega) (by omega)).le)
        (Set.mem_Ici.mpr (hpos_pair a d (by omega) hd (by omega)).le) (by linarith)
    unfold F at heq; rw [add_comm (x m) (x a), add_comm (x m) (x b)] at heq; linarith
  -- 2. 2A/3 < B
  have h23 : 2 * (x b - x a) < 3 * (x d - x c) := by
    have hne_am : ¬ (a = 0 ∧ m = 0) := by omega
    have ham_gt : (1 : ℝ) / 2 < Real.tanh (x a + x m) := by
      have hge : x 0 + x 1 ≤ x a + x m := by
        by_cases ha0 : a = 0
        · have hm1 : 1 ≤ m := by omega
          have : x 1 ≤ x m := by
            rcases eq_or_lt_of_le hm1 with rfl | hlt; exact le_rfl; exact (hx_inc 1 m hlt hm).le
          rw [ha0]; linarith
        · have ha1 : 1 ≤ a := by omega
          have h1 : x 1 ≤ x a := by
            rcases eq_or_lt_of_le ha1 with rfl | hlt; exact le_rfl; exact (hx_inc 1 a hlt (by omega)).le
          have h2 : x 0 ≤ x m := by
            rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hlt; exact le_rfl; exact (hx_inc 0 m hlt hm).le
          linarith
      have hbase : (1 : ℝ) / 2 < Real.tanh (x 0 + x 1) := by
        have := tanh_gt_of_exp_sq_gt (show (0:ℝ) < 3 by norm_num) h01
        norm_num at this; exact this
      exact hbase.trans_le (tanh_strictMono.monotone hge)
    have had_gt : (5 : ℝ) / 6 < Real.tanh (x a + x d) := by
      have hge : x 0 + x 2 ≤ x a + x d := by
        have ha0 : x 0 ≤ x a := by
          rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | hlt; exact le_rfl; exact (hx_inc 0 a hlt (by omega)).le
        have hd2 : x 2 ≤ x d := by
          rcases eq_or_lt_of_le (show 2 ≤ d by omega) with rfl | hlt; exact le_rfl; exact (hx_inc 2 d hlt hd).le
        linarith
      have hbase : (5 : ℝ) / 6 < Real.tanh (x 0 + x 2) := by
        have := tanh_gt_of_exp_sq_gt (show (0:ℝ) < 11 by norm_num) h02
        norm_num at this; exact this
      exact hbase.trans_le (tanh_strictMono.monotone hge)
    have hL1 := (g_diff_bounds (by linarith : x a + x m < x b + x m)
      (fun s hs => ham_gt.trans_le (tanh_strictMono.monotone hs.1))
      (fun s _ => tanh_lt_one s)).1
    have hL2 := (g_diff_bounds (by linarith : x a + x d < x b + x d)
      (fun s hs => had_gt.trans_le (tanh_strictMono.monotone hs.1))
      (fun s _ => tanh_lt_one s)).1
    have hU1 := (g_diff_bounds (by linarith : x c + x m < x d + x m)
      (fun s _ => show -2 < Real.tanh s by linarith [Real.neg_one_lt_tanh s])
      (fun s _ => tanh_lt_one s)).2
    have hU2 := (g_diff_bounds (by linarith : x b + x c < x b + x d)
      (fun s _ => show -2 < Real.tanh s by linarith [Real.neg_one_lt_tanh s])
      (fun s _ => tanh_lt_one s)).2
    have hL1' : (1 : ℝ) / 2 * (x b - x a) < g (x b + x m) - g (x a + x m) := by linarith
    have hL2' : (5 : ℝ) / 6 * (x b - x a) < g (x d + x b) - g (x d + x a) := by
      rw [add_comm (x b) (x d), add_comm (x a) (x d)] at hL2; linarith
    have hU1' : g (x d + x m) - g (x c + x m) < x d - x c := by linarith
    have hU2' : g (x d + x b) - g (x b + x c) < x d - x c := by
      rw [add_comm (x b) (x d)] at hU2; linarith
    unfold F at heq; rw [add_comm (x m) (x a), add_comm (x m) (x b)] at heq
    rw [add_comm (x a) (x d)] at heq
    linarith
  -- 3. Strict comparison in `r`: via `FRat` identity
  have hcmp : ∀ r ≤ 5, ¬ (r = 0 ∧ a = 0) →
      (r < m → F x b c r < F x a d r) ∧ (m < r → F x a d r < F x b c r) := by
    intro r hr hne
    set y : Nat → ℝ := fun i => Real.exp (2 * x i)
    have hy_pos : ∀ i, 0 < y i := fun i => Real.exp_pos _
    have hy_eq : FRat y a d m = FRat y b c m := (F_eq_iff_FRat_eq x a d m b c m).mp heq
    have hdiff_id : ∀ p, FRat y a d p - FRat y b c p =
        (fRat (y a) + fRat (y d) - fRat (y b) - fRat (y c)) +
        (y a * y d - y b * y c) * (y p - (y a * y d * y b * y c * y p)⁻¹) := by
      intro p
      unfold FRat fRat
      have ha' := (hy_pos a).ne'; have hb' := (hy_pos b).ne'
      have hc' := (hy_pos c).ne'; have hd' := (hy_pos d).ne'; have hp' := (hy_pos p).ne'
      field_simp; ring
    have hprod_lt : y a * y d < y b * y c := by
      simp only [y, ← Real.exp_add]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hphi_lt : ∀ {p q : Nat}, p < q → q ≤ 5 → ¬ (p = 0 ∧ a = 0) →
        y p - (y a * y d * y b * y c * y p)⁻¹ < y q - (y a * y d * y b * y c * y q)⁻¹ := by
      intro p q hpq hq _
      have hyp_lt : y p < y q := Real.exp_lt_exp.mpr (by linarith [hx_inc p q hpq hq])
      have hinv_lt : (y a * y d * y b * y c * y q)⁻¹ < (y a * y d * y b * y c * y p)⁻¹ :=
        inv_strictAnti₀ (by positivity) (mul_lt_mul_of_pos_left hyp_lt (by positivity))
      linarith
    constructor
    · intro hrm
      rw [F_lt_iff_FRat_lt]
      have h1 := hdiff_id r
      have h2 := hdiff_id m
      have h3 := hphi_lt hrm hm hne
      nlinarith
    · intro hmr
      rw [F_lt_iff_FRat_lt]
      have h1 := hdiff_id r
      have h2 := hdiff_id m
      have h3 := hphi_lt hmr hr (by omega)
      nlinarith
  exact ⟨by linarith, by linarith, hcmp⟩

theorem same_branch_real_impossible (t : Nat → ℝ)
    (ht_pos : ∀ i ≤ 5, 0 < t i)
    (ht_inc : ∀ i j, i < j → j ≤ 5 → t i < t j)
    (hd1 : 4 * (t 0 ^ 2 + (t 0)⁻¹ ^ 2) ≤ (t 1 - t 0) ^ 2 + ((t 1)⁻¹ - (t 0)⁻¹) ^ 2)
    (hd2 : 4 * (t 0 ^ 2 + (t 0)⁻¹ ^ 2) ≤ (t 2 - t 1) ^ 2 + ((t 2)⁻¹ - (t 1)⁻¹) ^ 2)
    (hbad : ∀ om < 6, ∃ w ∈ Erdos827SameBranch.opts om,
      let (a, b, c, d, m) := w
      F (fun i => Real.log (t i)) a d m = F (fun i => Real.log (t i)) b c m) :
    False := by
  set x : Nat → ℝ := fun i => Real.log (t i)
  have hx_inc : ∀ i j, i < j → j ≤ 5 → x i < x j :=
    fun i j hij hj => Real.log_lt_log (ht_pos i (by omega)) (ht_inc i j hij hj)
  have hsc := shortest_chord_bounds (ht_pos 0 (by omega)) (ht_inc 0 1 (by omega) (by omega))
    (ht_inc 1 2 (by omega) (by omega)) hd1 hd2
  have hexp_eq : ∀ i j, i ≤ 5 → j ≤ 5 → Real.exp (2 * (x i + x j)) = (t i * t j) ^ 2 := by
    intro i j hi hj
    rw [show 2 * (x i + x j) = 2 * Real.log (t i * t j) by
      simp only [x]; rw [Real.log_mul (ht_pos i hi).ne' (ht_pos j hj).ne']]
    rw [show (2 : ℝ) * Real.log (t i * t j) = Real.log ((t i * t j) ^ 2) by
      rw [Real.log_pow]; ring]
    exact Real.exp_log (sq_pos_of_pos (mul_pos (ht_pos i hi) (ht_pos j hj)))
  have h01 : 3 < Real.exp (2 * (x 0 + x 1)) := by rw [hexp_eq 0 1 (by omega) (by omega)]; exact hsc.2.1
  have h02 : 11 < Real.exp (2 * (x 0 + x 2)) := by rw [hexp_eq 0 2 (by omega) (by omega)]; exact hsc.2.2.1
  have h12 : 11 < Real.exp (2 * (x 1 + x 2)) := by rw [hexp_eq 1 2 (by omega) (by omega)]; exact hsc.2.2.2
  have hpos_pair : ∀ i j, i ≤ 5 → j ≤ 5 → ¬ (i = 0 ∧ j = 0) → 0 < x i + x j := by
    intro i j hi hj hne
    have hge : x 0 + x 1 ≤ x i + x j := by
      by_cases hi0 : i = 0
      · have hj1 : 1 ≤ j := by omega
        have : x 1 ≤ x j := by rcases eq_or_lt_of_le hj1 with rfl | hlt; exact le_rfl; exact (hx_inc 1 j hlt hj).le
        rw [hi0]; linarith
      · have hi1 : 1 ≤ i := by omega
        have h1 : x 1 ≤ x i := by rcases eq_or_lt_of_le hi1 with rfl | hlt; exact le_rfl; exact (hx_inc 1 i hlt hi).le
        have h2 : x 0 ≤ x j := by rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hlt; exact le_rfl; exact (hx_inc 0 j hlt hj).le
        linarith
    have : 0 < 2 * (x 0 + x 1) := by
      have : Real.exp 0 < Real.exp (2 * (x 0 + x 1)) := by rw [Real.exp_zero]; linarith
      exact Real.exp_lt_exp.mp this
    linarith
  have hpick : ∀ om < 6, ∃ w ∈ Erdos827SameBranch.opts om,
      F x w.1 w.2.2.2.1 w.2.2.2.2 = F x w.2.1 w.2.2.1 w.2.2.2.2 := fun om hom => hbad om hom
  choose wf hwf_mem hwf_eq using hpick
  let ws : List Erdos827SameBranch.W :=
    [wf 0 (by omega), wf 1 (by omega), wf 2 (by omega),
     wf 3 (by omega), wf 4 (by omega), wf 5 (by omega)]
  have hws_len : ws.length = 6 := rfl
  have hsat : ∀ o < 6, ws.getD o (0,0,0,0,0) ∈ Erdos827SameBranch.opts o := by
    intro o ho; interval_cases o <;> simpa [ws] using hwf_mem _ (by omega)
  have hwf_prop : ∀ w ∈ ws, ∃ a b c d m, w = (a, b, c, d, m) ∧
      a < b ∧ b < c ∧ c < d ∧ d ≤ 5 ∧ m ≤ 5 ∧ (m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d) ∧
      F x a d m = F x b c m := by
    intro w hw
    have hex_o : ∃ o < 6, w ∈ Erdos827SameBranch.opts o ∧ F x w.1 w.2.2.2.1 w.2.2.2.2 = F x w.2.1 w.2.2.1 w.2.2.2.2 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, hwf_mem 0 (by omega), hwf_eq 0 (by omega)⟩
      · exact ⟨1, by omega, hwf_mem 1 (by omega), hwf_eq 1 (by omega)⟩
      · exact ⟨2, by omega, hwf_mem 2 (by omega), hwf_eq 2 (by omega)⟩
      · exact ⟨3, by omega, hwf_mem 3 (by omega), hwf_eq 3 (by omega)⟩
      · exact ⟨4, by omega, hwf_mem 4 (by omega), hwf_eq 4 (by omega)⟩
      · exact ⟨5, by omega, hwf_mem 5 (by omega), hwf_eq 5 (by omega)⟩
    obtain ⟨o, ho, hmem, heq⟩ := hex_o
    rcases w with ⟨a, b, c, d, m⟩
    have hbounds : a < b ∧ b < c ∧ c < d ∧ d ≤ 5 ∧ m ≤ 5 ∧ (m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d) := by
      have hbool : ∀ o < 6, (Erdos827SameBranch.opts o).all (fun w =>
          let (a, b, c, d, m) := w
          decide (a < b ∧ b < c ∧ c < d ∧ d ≤ 5 ∧ m ≤ 5 ∧ m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d)) = true := by
        decide +kernel
      have h := List.all_eq_true.mp (hbool o ho) (a, b, c, d, m) hmem
      simp only [decide_eq_true_eq] at h
      exact h
    exact ⟨a, b, c, d, m, rfl, hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2.1,
      hbounds.2.2.2.2.1, hbounds.2.2.2.2.2, heq⟩
  have hok : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → Erdos827SameBranch.okPair u v = true := by
    intro u hu v hv hne
    obtain ⟨a, b, c, d, m, rfl, hab, hbc, hcd, hd, hm, hm_ne, heq_u⟩ := hwf_prop u hu
    obtain ⟨p, q, r, s, n, rfl, hpq, hqr, hrs, hs, hn, hn_ne, heq_v⟩ := hwf_prop v hv
    have not_dom : ∀ {a b c d m p q r s n : Nat},
        (a, b, c, d, m) ≠ (p, q, r, s, n) →
        a < b → b < c → c < d → d ≤ 5 → m ≤ 5 → (m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d) →
        F x a d m = F x b c m →
        p < q → q < r → r < s → s ≤ 5 → n ≤ 5 → (n ≠ p ∧ n ≠ q ∧ n ≠ r ∧ n ≠ s) →
        F x p s n = F x q r n →
        Erdos827SameBranch.dominates (a, b, c, d, m) (p, q, r, s, n) = false := by
      intro a b c d m p q r s n hne hab hbc hcd hd hm hm_ne heq_u hpq hqr hrs hs hn hn_ne heq_v
      by_contra hcon
      simp only [Bool.not_eq_false, Erdos827SameBranch.dominates, decide_eq_true_eq] at hcon
      rcases hcon with ⟨hmp0, hpa, hbq, hcr, hsd, hmn⟩
      have hle_x : ∀ i j, i ≤ j → j ≤ 5 → x i ≤ x j := fun i j hij hj => by
        rcases eq_or_lt_of_le hij with rfl | hlt; exact le_rfl; exact (hx_inc i j hlt hj).le
      have hF_le : F x p s m ≤ F x a d m := by
        have h1 : g (x p + x s) ≤ g (x a + x d) :=
          g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair p s (by omega) hs (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair a d (by omega) hd (by omega)).le) (by linarith [hle_x p a hpa (by omega), hle_x s d hsd hd])
        have h2 : g (x s + x m) ≤ g (x d + x m) :=
          g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair s m hs hm (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair d m hd hm (by omega)).le) (by linarith [hle_x s d hsd hd])
        have h3 : g (x m + x p) ≤ g (x m + x a) :=
          g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair m p hm (by omega) (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair m a hm (by omega) (by omega)).le) (by linarith [hle_x p a hpa (by omega)])
        unfold F; linarith
      have hF_le2 : F x b c m ≤ F x q r m := by
        have h1 : g (x b + x c) ≤ g (x q + x r) :=
          g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair b c (by omega) (by omega) (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair q r (by omega) (by omega) (by omega)).le) (by linarith [hle_x b q hbq (by omega), hle_x c r hcr (by omega)])
        have h2 : g (x c + x m) ≤ g (x r + x m) :=
          g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair c m (by omega) hm (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair r m (by omega) hm (by omega)).le) (by linarith [hle_x c r hcr (by omega)])
        have h3 : g (x m + x b) ≤ g (x m + x q) :=
          g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair m b hm (by omega) (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair m q hm (by omega) (by omega)).le) (by linarith [hle_x b q hbq (by omega)])
        unfold F; linarith
      have hcmp_v := (witness_gap_and_cmp x hx_inc h01 h02 h12 hpq hqr hrs hs hn hn_ne heq_v).2.2
      have hstrict_lt : p < a ∨ b < q ∨ c < r ∨ s < d ∨ m < n := by
        by_contra hall; push Not at hall
        have ea : a = p := by omega
        have eb : b = q := by omega
        have ec : c = r := by omega
        have ed : d = s := by omega
        have em : m = n := by omega
        exact hne (by subst ea eb ec ed em; rfl)
      rcases eq_or_lt_of_le hmn with hmeq | hmlt
      · subst hmeq
        rcases hstrict_lt with hlt | hlt | hlt | hlt | hlt
        · have : g (x p + x s) < g (x a + x d) :=
            g_strictMonoOn_pos (Set.mem_Ici.mpr (hpos_pair p s (by omega) hs (by omega)).le)
              (Set.mem_Ici.mpr (hpos_pair a d (by omega) hd (by omega)).le)
              (by linarith [hx_inc p a hlt (by omega), hle_x s d hsd hd])
          have h2 := g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair s m hs hm (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair d m hd hm (by omega)).le) (by linarith [hle_x s d hsd hd])
          have h3 := g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair m p hm (by omega) (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair m a hm (by omega) (by omega)).le) (by linarith [hle_x p a hpa (by omega)])
          unfold F at *; linarith
        · have : g (x b + x c) < g (x q + x r) :=
            g_strictMonoOn_pos (Set.mem_Ici.mpr (hpos_pair b c (by omega) (by omega) (by omega)).le)
              (Set.mem_Ici.mpr (hpos_pair q r (by omega) (by omega) (by omega)).le)
              (by linarith [hx_inc b q hlt (by omega), hle_x c r hcr (by omega)])
          have h2 := g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair c m (by omega) hm (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair r m (by omega) hm (by omega)).le) (by linarith [hle_x c r hcr (by omega)])
          have h3 := g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair m b hm (by omega) (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair m q hm (by omega) (by omega)).le) (by linarith [hle_x b q hbq (by omega)])
          unfold F at *; linarith
        · have : g (x b + x c) < g (x q + x r) :=
            g_strictMonoOn_pos (Set.mem_Ici.mpr (hpos_pair b c (by omega) (by omega) (by omega)).le)
              (Set.mem_Ici.mpr (hpos_pair q r (by omega) (by omega) (by omega)).le)
              (by linarith [hle_x b q hbq (by omega), hx_inc c r hlt (by omega)])
          have h2 := g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair c m (by omega) hm (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair r m (by omega) hm (by omega)).le) (by linarith [hle_x c r hcr (by omega)])
          have h3 := g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair m b hm (by omega) (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair m q hm (by omega) (by omega)).le) (by linarith [hle_x b q hbq (by omega)])
          unfold F at *; linarith
        · have : g (x p + x s) < g (x a + x d) :=
            g_strictMonoOn_pos (Set.mem_Ici.mpr (hpos_pair p s (by omega) hs (by omega)).le)
              (Set.mem_Ici.mpr (hpos_pair a d (by omega) hd (by omega)).le)
              (by linarith [hle_x p a hpa (by omega), hx_inc s d hlt hd])
          have h2 := g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair s m hs hm (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair d m hd hm (by omega)).le) (by linarith [hle_x s d hsd hd])
          have h3 := g_monoOn_pos (Set.mem_Ici.mpr (hpos_pair m p hm (by omega) (by omega)).le)
            (Set.mem_Ici.mpr (hpos_pair m a hm (by omega) (by omega)).le) (by linarith [hle_x p a hpa (by omega)])
          unfold F at *; linarith
        · omega
      · have hgt : F x q r m < F x p s m := (hcmp_v m hm (by omega)).1 hmlt
        linarith
    simp only [Erdos827SameBranch.okPair,
      not_dom hne hab hbc hcd hd hm hm_ne heq_u hpq hqr hrs hs hn hn_ne heq_v,
      not_dom hne.symm hpq hqr hrs hs hn hn_ne heq_v hab hbc hcd hd hm hm_ne heq_u,
      Bool.false_or, Bool.not_false]
  let gap : Nat → ℝ := fun r => x (r + 1) - x r
  have hgap_pos : ∀ r < 5, 0 < gap r := fun r hr => sub_pos.mpr (hx_inc r (r + 1) (by omega) (by omega))
  have hgap_sum : ∀ (p q : Nat), p ≤ q → q ≤ 5 →
      ((List.range 5).map fun r => (if decide (p ≤ r ∧ r < q) then (1 : Int) else 0 : ℝ) * gap r).sum =
      x q - x p := by
    intro p q hpq hq
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, gap]
    interval_cases q <;> interval_cases p <;> simp <;> ring
  have hgap_ok : ∀ w ∈ ws, ∀ wh : Bool,
      0 < (List.range 5).foldl (fun acc r => acc + (Erdos827SameBranch.gapCoeff w wh r : ℝ) * gap r) 0 := by
    intro w hw wh
    obtain ⟨a, b, c, d, m, rfl, hab, hbc, hcd, hd, hm, hm_ne, heq⟩ := hwf_prop w hw
    have hg := witness_gap_and_cmp x hx_inc h01 h02 h12 hab hbc hcd hd hm hm_ne heq
    rw [Erdos827SameBranch.foldl_add_eq_sum, zero_add]
    have hs1 : ((List.range 5).map fun r => (Erdos827SameBranch.gapCoeff (a, b, c, d, m) false r : ℝ) * gap r).sum =
        (x b - x a) - (x d - x c) := by
      have ha_s := hgap_sum a b hab.le (by omega)
      have hc_s := hgap_sum c d hcd.le hd
      have hterm : ∀ r, (Erdos827SameBranch.gapCoeff (a, b, c, d, m) false r : ℝ) * gap r =
          (if decide (a ≤ r ∧ r < b) then (1 : Int) else 0 : ℝ) * gap r -
          (if decide (c ≤ r ∧ r < d) then (1 : Int) else 0 : ℝ) * gap r := by
        intro r; unfold Erdos827SameBranch.gapCoeff
        by_cases h1 : a ≤ r ∧ r < b <;> by_cases h2 : c ≤ r ∧ r < d <;> simp [h1, h2]
      simp_rw [hterm]
      rw [← ha_s, ← hc_s]
      simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil]; ring
    have hs2 : ((List.range 5).map fun r => (Erdos827SameBranch.gapCoeff (a, b, c, d, m) true r : ℝ) * gap r).sum =
        3 * (x d - x c) - 2 * (x b - x a) := by
      have ha_s := hgap_sum a b hab.le (by omega)
      have hc_s := hgap_sum c d hcd.le hd
      have hterm : ∀ r, (Erdos827SameBranch.gapCoeff (a, b, c, d, m) true r : ℝ) * gap r =
          3 * ((if decide (c ≤ r ∧ r < d) then (1 : Int) else 0 : ℝ) * gap r) -
          2 * ((if decide (a ≤ r ∧ r < b) then (1 : Int) else 0 : ℝ) * gap r) := by
        intro r; unfold Erdos827SameBranch.gapCoeff
        by_cases h1 : a ≤ r ∧ r < b <;> by_cases h2 : c ≤ r ∧ r < d <;> simp [h1, h2] <;> ring
      simp_rw [hterm]
      rw [← ha_s, ← hc_s]
      simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil]; ring
    cases wh
    · rw [hs1]; exact hg.1
    · rw [hs2]; exact hg.2.1
  let F_T : Erdos827SameBranch.T → ℝ := fun ⟨i, j, k⟩ => F x i j k
  have hF_norm : ∀ i j k, F_T (Erdos827SameBranch.normT i j k) = F x i j k := F_symm_perm x
  have heq_edge : ∀ t1 t2, Erdos827SameBranch.isEqEdge ws t1 t2 = true → F_T t1 = F_T t2 := by
    intro t1 t2 h
    simp only [Erdos827SameBranch.isEqEdge, List.any_eq_true, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨w, hw, hpair⟩
    obtain ⟨a, b, c, d, m, rfl, _, _, _, _, _, _, heq⟩ := hwf_prop w hw
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hF_norm, hF_norm]; exact heq
    · rw [hF_norm, hF_norm]; exact heq.symm
  have hlt_edge : ∀ t1 t2, Erdos827SameBranch.isStrictEdge ws t1 t2 = true → F_T t1 < F_T t2 := by
    intro t1 t2 h
    simp only [Erdos827SameBranch.isStrictEdge, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, List.any_eq_true, List.mem_range, Erdos827SameBranch.validT, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hi, hj, hk, hne⟩, ⟨_, _, ht2_le, ht2_ne⟩⟩, hcase⟩
    have hv1 : ¬ (t1.1 = 0 ∧ t1.2.1 = 0) := hne
    have hv2 : ¬ (t1.2.1 = 0 ∧ t1.2.2 = 0) := fun ⟨h1, _⟩ => hne ⟨Nat.le_zero.mp (hi.trans h1.le), h1⟩
    have hv3 : ¬ (t1.2.2 = 0 ∧ t1.1 = 0) := fun ⟨h1, h2⟩ => hne ⟨h2, Nat.le_zero.mp (hj.trans h1.le)⟩
    have hms := F_mono_step x hx_inc hpos_pair (hi.trans (hj.trans hk)) (hj.trans hk) hk hv1 hv2 hv3
    rcases hcase with ((he1 | he2) | he3) | ⟨w, hw, r, hr, hcmp⟩
    · have hle := (normT_third_ge (t1.1 + 1) t1.2.1 t1.2.2).1
      rw [he1] at hle
      have hlt5 : t1.1 < 5 := Nat.lt_of_succ_le (hle.trans ht2_le)
      change F x t1.1 t1.2.1 t1.2.2 < F_T t2
      rw [← he1, hF_norm]; exact hms.1 hlt5
    · have hle := (normT_third_ge t1.1 (t1.2.1 + 1) t1.2.2).2.1
      rw [he2] at hle
      have hlt5 : t1.2.1 < 5 := Nat.lt_of_succ_le (hle.trans ht2_le)
      change F x t1.1 t1.2.1 t1.2.2 < F_T t2
      rw [← he2, hF_norm]; exact hms.2.1 hlt5
    · have hle := (normT_third_ge t1.1 t1.2.1 (t1.2.2 + 1)).2.2
      rw [he3] at hle
      have hlt5 : t1.2.2 < 5 := Nat.lt_of_succ_le (hle.trans ht2_le)
      change F x t1.1 t1.2.1 t1.2.2 < F_T t2
      rw [← he3, hF_norm]; exact hms.2.2 hlt5
    · obtain ⟨a, b, c, d, m, rfl, hab, hbc, hcd, hd, hm, hm_ne, heq⟩ := hwf_prop w hw
      have hcw := (witness_gap_and_cmp x hx_inc h01 h02 h12 hab hbc hcd hd hm hm_ne heq).2.2 r (by omega)
      rcases hcmp with ⟨⟨hrlt, ht1⟩, ht2⟩ | ⟨⟨hmlt, ht1⟩, ht2⟩
      · have hne_ra : ¬ (r = 0 ∧ a = 0) := by
          intro ⟨hr0, ha0⟩; subst hr0; subst ha0
          have : Erdos827SameBranch.normT 0 d 0 = (0, 0, d) := by
            unfold Erdos827SameBranch.normT; simp [show 0 ≤ d by omega, show ¬ d = 0 by omega]
          simp only at ht2
          rw [this] at ht2
          rw [← ht2] at ht2_ne
          exact ht2_ne ⟨rfl, rfl⟩
        rw [← ht1, ← ht2, hF_norm, hF_norm]; exact (hcw hne_ra).1 hrlt
      · rw [← ht1, ← ht2, hF_norm, hF_norm]; exact (hcw (by omega)).2 hmlt
  exact Erdos827SameBranch.same_branch_combo_false ws F_T gap hws_len hsat hok hgap_pos hgap_ok heq_edge hlt_edge

end HypBridge

/-- Canonical point on the rectangular hyperbola `x * y = 1`. -/
private noncomputable def P (t : ℝ) : ℝ² := !₂[t, t⁻¹]

private lemma dist_sq_eq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma P_inj {s t : ℝ} (h : P s = P t) : s = t := by
  have := congrArg (fun p : ℝ² => p 0) h
  simpa [P] using this

private lemma P_on_circle {t₁ t₂ t₃ : ℝ} (h1 : t₁ ≠ 0) (h2 : t₂ ≠ 0) (h3 : t₃ ≠ 0) :
    let c : ℝ² := !₂[(t₁ + t₂ + t₃ + (t₁ * t₂ * t₃)⁻¹) / 2,
                     (t₁⁻¹ + t₂⁻¹ + t₃⁻¹ + t₁ * t₂ * t₃) / 2]
    let rad2 : ℝ := ((t₁^2 + t₁⁻¹^2) + (t₂^2 + t₂⁻¹^2) + (t₃^2 + t₃⁻¹^2) +
                   ((t₁ * t₂ * t₃)^2 + (t₁ * t₂ * t₃)⁻¹^2)) / 4
    dist (P t₁) c ^ 2 = rad2 ∧ dist (P t₂) c ^ 2 = rad2 ∧ dist (P t₃) c ^ 2 = rad2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [dist_sq_eq]; simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring)

private lemma two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private lemma radius_unique_P {t₁ t₂ t₃ : ℝ}
    (h1 : t₁ ≠ 0) (h2 : t₂ ≠ 0) (h3 : t₃ ≠ 0)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    {r : ℝ} (hr : OnCircleOfRadius {P t₁, P t₂, P t₃} r) :
    4 * r ^ 2 = HypBridge.FRat (fun i => match i with | 0 => t₁^2 | 1 => t₂^2 | _ => t₃^2) 0 1 2 := by
  have hpc := P_on_circle h1 h2 h3
  set c0 : ℝ² := !₂[(t₁ + t₂ + t₃ + (t₁ * t₂ * t₃)⁻¹) / 2,
                    (t₁⁻¹ + t₂⁻¹ + t₃⁻¹ + t₁ * t₂ * t₃) / 2]
  set r0 : ℝ := Real.sqrt (((t₁^2 + t₁⁻¹^2) + (t₂^2 + t₂⁻¹^2) + (t₃^2 + t₃⁻¹^2) +
                 ((t₁ * t₂ * t₃)^2 + (t₁ * t₂ * t₃)⁻¹^2)) / 4)
  have hrad_nn : 0 ≤ ((t₁^2 + t₁⁻¹^2) + (t₂^2 + t₂⁻¹^2) + (t₃^2 + t₃⁻¹^2) +
                 ((t₁ * t₂ * t₃)^2 + (t₁ * t₂ * t₃)⁻¹^2)) / 4 := by positivity
  have hc0_eq : ∀ p ∈ ({P t₁, P t₂, P t₃} : Finset ℝ²), dist p c0 = r0 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [show r0 = Real.sqrt (dist (P t₁) c0 ^ 2) by rw [hpc.1], Real.sqrt_sq dist_nonneg]
    · rw [show r0 = Real.sqrt (dist (P t₂) c0 ^ 2) by rw [hpc.2.1], Real.sqrt_sq dist_nonneg]
    · rw [show r0 = Real.sqrt (dist (P t₃) c0 ^ 2) by rw [hpc.2.2], Real.sqrt_sq dist_nonneg]
  obtain ⟨c, hc⟩ := hr
  have hr_eq : r = r0 := by
    by_cases hce : c = c0
    · subst hce
      exact (hc (P t₁) (by simp)).symm.trans (hc0_eq (P t₁) (by simp))
    · exfalso
      have hne12 : P t₁ ≠ P t₂ := fun e => h12 (P_inj e)
      have h3eq := two_distances hce hne12
        (hc (P t₁) (by simp))
        (hc (P t₂) (by simp))
        (hc (P t₃) (by simp))
        (hc0_eq (P t₁) (by simp))
        (hc0_eq (P t₂) (by simp))
        (hc0_eq (P t₃) (by simp))
      rcases h3eq with e | e
      · exact h13 (P_inj e.symm)
      · exact h23 (P_inj e.symm)
  rw [hr_eq, Real.sq_sqrt hrad_nn]
  simp only [HypBridge.FRat, HypBridge.fRat, ← inv_pow]
  ring

private lemma P_not_collinear {t₁ t₂ t₃ : ℝ}
    (h1 : t₁ ≠ 0) (h2 : t₂ ≠ 0) (h3 : t₃ ≠ 0)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    ¬ Collinear ℝ ({P t₁, P t₂, P t₃} : Set ℝ²) := by
  intro hcol
  have hdet : ((P t₂ 0 - P t₁ 0) * (P t₃ 1 - P t₁ 1) - (P t₂ 1 - P t₁ 1) * (P t₃ 0 - P t₁ 0)) = 0 := by
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p0, v, hv⟩ := hcol
    obtain ⟨r₁, hr₁⟩ := hv (P t₁) (by simp)
    obtain ⟨r₂, hr₂⟩ := hv (P t₂) (by simp)
    obtain ⟨r₃, hr₃⟩ := hv (P t₃) (by simp)
    have e2 : P t₂ - P t₁ = (r₂ - r₁) • v := by rw [hr₂, hr₁]; simp [vadd_eq_add, sub_smul]
    have e3 : P t₃ - P t₁ = (r₃ - r₁) • v := by rw [hr₃, hr₁]; simp [vadd_eq_add, sub_smul]
    have h20 := congrArg (fun p : ℝ² => p 0) e2
    have h21 := congrArg (fun p : ℝ² => p 1) e2
    have h30 := congrArg (fun p : ℝ² => p 0) e3
    have h31 := congrArg (fun p : ℝ² => p 1) e3
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h20 h21 h30 h31
    rw [h20, h21, h30, h31]; ring
  simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hfact : (t₂ - t₁) * (t₃ - t₁) * (t₂ - t₃) = 0 := by
    have hmul : t₁ * t₂ * t₃ * ((t₂ - t₁) * (t₃⁻¹ - t₁⁻¹) - (t₂⁻¹ - t₁⁻¹) * (t₃ - t₁)) =
        -((t₂ - t₁) * (t₃ - t₁) * (t₂ - t₃)) := by
      calc t₁ * t₂ * t₃ * ((t₂ - t₁) * (t₃⁻¹ - t₁⁻¹) - (t₂⁻¹ - t₁⁻¹) * (t₃ - t₁))
          = (t₂ - t₁) * (t₁ * t₂ * t₃ * (t₃⁻¹ - t₁⁻¹)) - (t₃ - t₁) * (t₁ * t₂ * t₃ * (t₂⁻¹ - t₁⁻¹)) := by ring
        _ = (t₂ - t₁) * (t₂ * (t₁ - t₃)) - (t₃ - t₁) * (t₃ * (t₁ - t₂)) := by
            rw [show t₁ * t₂ * t₃ * (t₃⁻¹ - t₁⁻¹) = t₂ * (t₁ - t₃) by field_simp [h1, h3],
                show t₁ * t₂ * t₃ * (t₂⁻¹ - t₁⁻¹) = t₃ * (t₁ - t₂) by field_simp [h1, h2]]
        _ = -((t₂ - t₁) * (t₃ - t₁) * (t₂ - t₃)) := by ring
    have hd' : (t₂ - t₁) * (t₃⁻¹ - t₁⁻¹) - (t₂⁻¹ - t₁⁻¹) * (t₃ - t₁) = 0 := hdet
    rw [hd', mul_zero] at hmul
    linarith
  rcases mul_eq_zero.mp hfact with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact h12 (sub_eq_zero.mp h').symm
    · exact h13 (sub_eq_zero.mp h').symm
  · exact h23 (sub_eq_zero.mp h)

set_option maxHeartbeats 2000000 in
private lemma same_branch_geom (t : Nat → ℝ)
    (ht_pos : ∀ i ≤ 5, 0 < t i)
    (ht_inc : ∀ i j, i < j → j ≤ 5 → t i < t j)
    (hd1 : dist (P (t 0)) (P (-t 0)) ≤ dist (P (t 1)) (P (t 0)))
    (hd2 : dist (P (t 0)) (P (-t 0)) ≤ dist (P (t 2)) (P (t 1))) :
    ∃ Y ⊆ (Finset.range 6).image (fun i => P (t i)), Y.card = 5 ∧ HasDistinctCircumradii Y := by
  have hd_sq : ∀ {p q : ℝ²}, dist (P (t 0)) (P (-t 0)) ≤ dist p q →
      4 * (t 0 ^ 2 + (t 0)⁻¹ ^ 2) ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    intro p q h
    have hsq := sq_le_sq' (by linarith [dist_nonneg (x := P (t 0)) (y := P (-t 0)), dist_nonneg (x := p) (y := q)]) h
    rw [dist_sq_eq, dist_sq_eq] at hsq
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, inv_neg] at hsq
    linarith
  have hd1' : 4 * (t 0 ^ 2 + (t 0)⁻¹ ^ 2) ≤ (t 1 - t 0) ^ 2 + ((t 1)⁻¹ - (t 0)⁻¹) ^ 2 := by
    simpa [P] using hd_sq hd1
  have hd2' : 4 * (t 0 ^ 2 + (t 0)⁻¹ ^ 2) ≤ (t 2 - t 1) ^ 2 + ((t 2)⁻¹ - (t 1)⁻¹) ^ 2 := by
    simpa [P] using hd_sq hd2
  have ht_inj : ∀ i j, i ≤ 5 → j ≤ 5 → t i = t j → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd heq (ht_inc i j h hj).ne
    · exact absurd heq.symm (ht_inc j i h hi).ne
  have hP_inj : ∀ i j, i ≤ 5 → j ≤ 5 → P (t i) = P (t j) → i = j :=
    fun i j hi hj h => ht_inj i j hi hj (P_inj h)
  by_contra hno
  push Not at hno
  have hbad : ∀ om < 6, ∃ w ∈ Erdos827SameBranch.opts om,
      let (a, b, c, d, m) := w
      HypBridge.F (fun i => Real.log (t i)) a d m = HypBridge.F (fun i => Real.log (t i)) b c m := by
    intro om hom
    set S5 : Finset Nat := (Finset.range 6).erase om
    set Y : Finset ℝ² := S5.image (fun i => P (t i))
    have hY_sub : Y ⊆ (Finset.range 6).image (fun i => P (t i)) :=
      Finset.image_subset_image (Finset.erase_subset om _)
    have hY_card : Y.card = 5 := by
      rw [Finset.card_image_of_injOn (fun i hi j hj he =>
        hP_inj i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)))
                   (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))) he)]
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hom), Finset.card_range]
    have hnot_rain : ¬ HasDistinctCircumradii Y := hno Y hY_sub hY_card
    unfold HasDistinctCircumradii at hnot_rain
    push Not at hnot_rain
    obtain ⟨T1, hT1Y, T2, hT2Y, hT1c, hT2c, hTne, r, hr1, hr2⟩ := hnot_rain
    -- Pull T1, T2 back to 3-element subsets of S5
    have hpull : ∀ T ⊆ Y, T.card = 3 → ∃ I ⊆ S5, I.card = 3 ∧ T = I.image (fun i => P (t i)) := by
      intro T hTY hTc
      let I := S5.filter (fun i => P (t i) ∈ T)
      have hIT : I.image (fun i => P (t i)) = T := by
        ext p; simp only [I, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨i, ⟨_, hiT⟩, rfl⟩; exact hiT
        · intro hpT
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (hTY hpT)
          exact ⟨i, ⟨hiS, hpT⟩, rfl⟩
      have hIc : I.card = 3 := by
        rw [← hTc, ← hIT, Finset.card_image_of_injOn]
        intro i hi j hj he
        exact hP_inj i j
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).1)))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1))) he
      exact ⟨I, Finset.filter_subset _ _, hIc, hIT.symm⟩
    obtain ⟨I1, hI1S, hI1c, rfl⟩ := hpull T1 hT1Y hT1c
    obtain ⟨I2, hI2S, hI2c, rfl⟩ := hpull T2 hT2Y hT2c
    have hIne : I1 ≠ I2 := fun e => hTne (by rw [e])
    have hFRat_eq : ∀ {i₁ i₂ i₃ j₁ j₂ j₃ : Nat},
        i₁ ≤ 5 → i₂ ≤ 5 → i₃ ≤ 5 → j₁ ≤ 5 → j₂ ≤ 5 → j₃ ≤ 5 →
        i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ → j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
        OnCircleOfRadius {P (t i₁), P (t i₂), P (t i₃)} r →
        OnCircleOfRadius {P (t j₁), P (t j₂), P (t j₃)} r →
        HypBridge.F (fun i => Real.log (t i)) i₁ i₂ i₃ = HypBridge.F (fun i => Real.log (t i)) j₁ j₂ j₃ := by
      intro i₁ i₂ i₃ j₁ j₂ j₃ h1 h2 h3 h4 h5 h6 n12 n13 n23 n45 n46 n56 hc1 hc2
      have r1 := radius_unique_P (ht_pos i₁ h1).ne' (ht_pos i₂ h2).ne' (ht_pos i₃ h3).ne'
        (fun e => n12 (ht_inj i₁ i₂ h1 h2 e)) (fun e => n13 (ht_inj i₁ i₃ h1 h3 e)) (fun e => n23 (ht_inj i₂ i₃ h2 h3 e)) hc1
      have r2 := radius_unique_P (ht_pos j₁ h4).ne' (ht_pos j₂ h5).ne' (ht_pos j₃ h6).ne'
        (fun e => n45 (ht_inj j₁ j₂ h4 h5 e)) (fun e => n46 (ht_inj j₁ j₃ h4 h6 e)) (fun e => n56 (ht_inj j₂ j₃ h5 h6 e)) hc2
      have heq_rat : HypBridge.FRat (fun i => Real.exp (2 * Real.log (t i))) i₁ i₂ i₃ =
          HypBridge.FRat (fun i => Real.exp (2 * Real.log (t i))) j₁ j₂ j₃ := by
        have hx : ∀ i ≤ 5, Real.exp (2 * Real.log (t i)) = t i ^ 2 := by
          intro i hi; rw [show (2 : ℝ) * Real.log (t i) = Real.log (t i ^ 2) by rw [Real.log_pow]; ring]
          exact Real.exp_log (sq_pos_of_pos (ht_pos i hi))
        have he1 : HypBridge.FRat (fun i => Real.exp (2 * Real.log (t i))) i₁ i₂ i₃ = 4 * r ^ 2 := by
          have hr1 := r1.symm
          simp only [HypBridge.FRat, HypBridge.fRat, hx i₁ h1, hx i₂ h2, hx i₃ h3] at hr1 ⊢
          exact hr1
        have he2 : HypBridge.FRat (fun i => Real.exp (2 * Real.log (t i))) j₁ j₂ j₃ = 4 * r ^ 2 := by
          have hr2 := r2.symm
          simp only [HypBridge.FRat, HypBridge.fRat, hx j₁ h4, hx j₂ h5, hx j₃ h6] at hr2 ⊢
          exact hr2
        rw [he1, he2]
      exact (HypBridge.F_eq_iff_FRat_eq (fun i => Real.log (t i)) i₁ i₂ i₃ j₁ j₂ j₃).mpr heq_rat
    -- Two distinct 3-subsets of a 5-set intersect in size 1 or 2.
    have hinter_le : (I1 ∩ I2).card ≤ 2 := by
      by_contra hcon; push Not at hcon
      have h1e : I1 ∩ I2 = I1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2e : I1 ∩ I2 = I2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hIne (h1e.symm.trans h2e)
    have hinter_ge : 1 ≤ (I1 ∩ I2).card := by
      have hu : (I1 ∪ I2).card ≤ 5 := by
        have := Finset.card_le_card (Finset.union_subset hI1S hI2S)
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hom), Finset.card_range] at this; exact this
      have := Finset.card_union_add_card_inter I1 I2; omega
    have hcard_cases : (I1 ∩ I2).card = 2 ∨ (I1 ∩ I2).card = 1 := by omega
    rcases hcard_cases with h2 | h1
    · -- Size 2 intersection (Type C): impossible since all t i > 0!
      exfalso
      obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp h2
      have h1' : (I1 \ (I1 ∩ I2)).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hI1c, h2]
      have h2' : (I2 \ (I1 ∩ I2)).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hI2c, h2]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1'
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h2'
      have hp1 : p ∈ I1 := (Finset.mem_inter.mp (by rw [hpq_eq]; simp)).1
      have hq1 : q ∈ I1 := (Finset.mem_inter.mp (by rw [hpq_eq]; simp)).1
      have hp2 : p ∈ I2 := (Finset.mem_inter.mp (by rw [hpq_eq]; simp)).2
      have hq2 : q ∈ I2 := (Finset.mem_inter.mp (by rw [hpq_eq]; simp)).2
      have hu1 : u ∈ I1 := (Finset.mem_sdiff.mp (by rw [hu]; simp)).1
      have hv2 : v ∈ I2 := (Finset.mem_sdiff.mp (by rw [hv]; simp)).1
      have hu_n : u ≠ p ∧ u ≠ q := by
        have hnot : u ∉ I1 ∩ I2 := (Finset.mem_sdiff.mp (show u ∈ I1 \ (I1 ∩ I2) by rw [hu]; simp)).2
        rw [hpq_eq] at hnot
        exact ⟨fun e => hnot (Finset.mem_insert.mpr (Or.inl e)),
               fun e => hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e)))⟩
      have hv_n : v ≠ p ∧ v ≠ q := by
        have hnot : v ∉ I1 ∩ I2 := (Finset.mem_sdiff.mp (show v ∈ I2 \ (I1 ∩ I2) by rw [hv]; simp)).2
        rw [hpq_eq] at hnot
        exact ⟨fun e => hnot (Finset.mem_insert.mpr (Or.inl e)),
               fun e => hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e)))⟩
      have huv : u ≠ v := by
        intro e; subst e
        exact (Finset.mem_sdiff.mp (by rw [hu]; simp)).2 (Finset.mem_inter.mpr ⟨hu1, hv2⟩)
      have hI1_eq : I1 = {p, q, u} := Finset.eq_of_subset_of_card_le
        (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        (by rw [hI1c, Finset.card_insert_of_notMem (by simp [hpq, hu_n.1.symm]),
                Finset.card_insert_of_notMem (by simp [hu_n.2.symm]), Finset.card_singleton]) |>.symm
      have hI2_eq : I2 = {p, q, v} := Finset.eq_of_subset_of_card_le
        (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        (by rw [hI2c, Finset.card_insert_of_notMem (by simp [hpq, hv_n.1.symm]),
                Finset.card_insert_of_notMem (by simp [hv_n.2.symm]), Finset.card_singleton]) |>.symm
      have hmem5 : ∀ z ∈ S5, z ≤ 5 := fun z hz => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hz))
      have hFeq := hFRat_eq (hmem5 p (hI1S hp1)) (hmem5 q (hI1S hq1)) (hmem5 u (hI1S hu1))
        (hmem5 p (hI2S hp2)) (hmem5 q (hI2S hq2)) (hmem5 v (hI2S hv2))
        hpq hu_n.1.symm hu_n.2.symm hpq hv_n.1.symm hv_n.2.symm
        (by simpa [hI1_eq] using hr1) (by simpa [hI2_eq] using hr2)
      -- Since all pairs have x i + x j > 0, F is strictly increasing in the third coordinate!
      set x : Nat → ℝ := fun i => Real.log (t i)
      have hx_inc : ∀ i j, i < j → j ≤ 5 → x i < x j :=
        fun i j hij hj => Real.log_lt_log (ht_pos i (by omega)) (ht_inc i j hij hj)
      have hsc := HypBridge.shortest_chord_bounds (ht_pos 0 (by omega)) (ht_inc 0 1 (by omega) (by omega))
        (ht_inc 1 2 (by omega) (by omega)) hd1' hd2'
      have h01 : 0 < x 0 + x 1 := by
        have h := hsc.2.1
        have he : Real.exp (2 * (x 0 + x 1)) = (t 0 * t 1) ^ 2 := by
          rw [show 2 * (x 0 + x 1) = Real.log ((t 0 * t 1) ^ 2) by
            simp only [x]; rw [Real.log_pow, Real.log_mul (ht_pos 0 (by omega)).ne' (ht_pos 1 (by omega)).ne']; ring]
          exact Real.exp_log (sq_pos_of_pos (mul_pos (ht_pos 0 (by omega)) (ht_pos 1 (by omega))))
        have : Real.exp 0 < Real.exp (2 * (x 0 + x 1)) := by rw [Real.exp_zero, he]; linarith
        linarith [Real.exp_lt_exp.mp this]
      have hpos_ne : ∀ i j, i ≤ 5 → j ≤ 5 → i ≠ j → 0 < x i + x j := by
        intro i j hi hj hne
        have hle_x : ∀ a b, a ≤ b → b ≤ 5 → x a ≤ x b := fun a b hab hb => by
          rcases eq_or_lt_of_le hab with rfl | hlt; exact le_rfl; exact (hx_inc a b hlt hb).le
        rcases lt_or_gt_of_ne hne with h | h
        · linarith [hle_x 0 i (Nat.zero_le _) hi, hle_x 1 j (by omega) hj]
        · linarith [hle_x 0 j (Nat.zero_le _) hj, hle_x 1 i (by omega) hi]
      have hmono_uv : ∀ {u' v' : Nat}, u' < v' → v' ≤ 5 → u' ≠ p → u' ≠ q → v' ≠ p → v' ≠ q →
          HypBridge.F x p q u' < HypBridge.F x p q v' := by
        intro u' v' hlt hv' nup nuq nvp nvq
        have hxl := hx_inc u' v' hlt hv'
        have ha : HypBridge.g (x q + x u') < HypBridge.g (x q + x v') :=
          HypBridge.g_strictMonoOn_pos (Set.mem_Ici.mpr (hpos_ne q u' (hmem5 q (hI1S hq1)) (by omega) nuq.symm).le)
            (Set.mem_Ici.mpr (by linarith [hpos_ne q u' (hmem5 q (hI1S hq1)) (by omega) nuq.symm])) (by linarith)
        have hb : HypBridge.g (x u' + x p) < HypBridge.g (x v' + x p) :=
          HypBridge.g_strictMonoOn_pos (Set.mem_Ici.mpr (hpos_ne u' p (by omega) (hmem5 p (hI1S hp1)) nup).le)
            (Set.mem_Ici.mpr (by linarith [hpos_ne u' p (by omega) (hmem5 p (hI1S hp1)) nup])) (by linarith)
        unfold HypBridge.F; linarith
      rcases lt_or_gt_of_ne huv with h | h
      · exact absurd hFeq (hmono_uv h (hmem5 v (hI2S hv2)) hu_n.1 hu_n.2 hv_n.1 hv_n.2).ne
      · exact absurd hFeq.symm (hmono_uv h (hmem5 u (hI1S hu1)) hv_n.1 hv_n.2 hu_n.1 hu_n.2).ne
    · -- Size 1 intersection (Type A): gives a witness `w ∈ opts om`!
      obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp h1
      have hmS : m ∈ S5 := hI1S (Finset.mem_inter.mp (by rw [hm_eq]; simp)).1
      have hrest : S5.erase m = (I1.erase m) ∪ (I2.erase m) := by
        have hdisj : Disjoint (I1.erase m) (I2.erase m) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          have hmem_i : z ∈ I1 ∩ I2 := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz1).2, (Finset.mem_erase.mp hz2).2⟩
          rw [hm_eq, Finset.mem_singleton] at hmem_i
          exact (Finset.mem_erase.mp hz1).1 hmem_i
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz
          have hz' := Finset.mem_union.mp hz
          rcases hz' with hz' | hz'
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz').1, hI1S (Finset.mem_erase.mp hz').2⟩
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz').1, hI2S (Finset.mem_erase.mp hz').2⟩
        · have h1m : m ∈ I1 := (Finset.mem_inter.mp (by rw [hm_eq]; simp)).1
          have h2m : m ∈ I2 := (Finset.mem_inter.mp (by rw [hm_eq]; simp)).2
          rw [Finset.card_erase_of_mem hmS,
              Finset.card_erase_of_mem (Finset.mem_range.mpr hom), Finset.card_range,
              Finset.card_union_of_disjoint hdisj,
              Finset.card_erase_of_mem h1m, Finset.card_erase_of_mem h2m, hI1c, hI2c]
      have hS5_list : ((List.range 6).filter (· ≠ om)).toFinset = S5 := by
        ext z; simp [S5, Finset.mem_erase, and_comm]
      have hlist : ∃ x0 x1 x2 x3 x4,
          ((List.range 6).filter (· ≠ om)) = [x0, x1, x2, x3, x4] ∧
          x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < x4 := by
        interval_cases om <;> first
          | exact ⟨1,2,3,4,5, by decide, by decide, by decide, by decide, by decide⟩
          | exact ⟨0,2,3,4,5, by decide, by decide, by decide, by decide, by decide⟩
          | exact ⟨0,1,3,4,5, by decide, by decide, by decide, by decide, by decide⟩
          | exact ⟨0,1,2,4,5, by decide, by decide, by decide, by decide, by decide⟩
          | exact ⟨0,1,2,3,5, by decide, by decide, by decide, by decide, by decide⟩
          | exact ⟨0,1,2,3,4, by decide, by decide, by decide, by decide, by decide⟩
      obtain ⟨x0, x1, x2, x3, x4, hl, h01, h12, h23, h34⟩ := hlist
      have hm_mem : m ∈ ({x0, x1, x2, x3, x4} : Finset Nat) := by
        rw [← hS5_list, hl] at hmS; simpa using hmS
      have hpair_eq : ∀ {a b c d : Nat},
          a < b → b < c → c < d → d ≤ 5 → m ≤ 5 →
          m ≠ a → m ≠ b → m ≠ c → m ≠ d →
          S5.erase m = {a, b, c, d} →
          HypBridge.F (fun i => Real.log (t i)) a d m = HypBridge.F (fun i => Real.log (t i)) b c m := by
        intro a b c d hab hbc hcd hd hm hma hmb hmc hmd h4
        have h1m : m ∈ I1 := (Finset.mem_inter.mp (by rw [hm_eq]; simp)).1
        have h2m : m ∈ I2 := (Finset.mem_inter.mp (by rw [hm_eq]; simp)).2
        have ha : a ∈ I1 ∨ a ∈ I2 := by
          have : a ∈ (I1.erase m) ∪ (I2.erase m) := by rw [← hrest, h4]; simp
          rcases Finset.mem_union.mp this with h | h
          · exact Or.inl (Finset.mem_of_mem_erase h)
          · exact Or.inr (Finset.mem_of_mem_erase h)
        have hmem_pair : ∀ (z : Nat), z ∈ ({a, b, c, d} : Finset Nat) → z ∈ I1.erase m ∨ z ∈ I2.erase m := by
          intro z hz; rw [← h4, hrest] at hz; exact Finset.mem_union.mp hz
        -- Actually, since `I1.erase m` and `I2.erase m` partition `{a,b,c,d}` into two 2-sets,
        -- the pair containing `a` is `{a,d}`, `{a,b}`, or `{a,c}` — and by `g_strictMonoOn_pos`
        -- the ONLY one that can satisfy `F(p,q,m) = F(r,s,m)` is `{a,d}` vs `{b,c}`!
        have hx_inc : ∀ i j, i < j → j ≤ 5 → Real.log (t i) < Real.log (t j) :=
          fun i j hij hj => Real.log_lt_log (ht_pos i (by omega)) (ht_inc i j hij hj)
        have hsc := HypBridge.shortest_chord_bounds (ht_pos 0 (by omega)) (ht_inc 0 1 (by omega) (by omega))
          (ht_inc 1 2 (by omega) (by omega)) hd1' hd2'
        have h01_pos : 0 < Real.log (t 0) + Real.log (t 1) := by
          have he : Real.exp (2 * (Real.log (t 0) + Real.log (t 1))) = (t 0 * t 1) ^ 2 := by
            rw [show 2 * (Real.log (t 0) + Real.log (t 1)) = Real.log ((t 0 * t 1) ^ 2) by
              rw [Real.log_pow, Real.log_mul (ht_pos 0 (by omega)).ne' (ht_pos 1 (by omega)).ne']; ring]
            exact Real.exp_log (sq_pos_of_pos (mul_pos (ht_pos 0 (by omega)) (ht_pos 1 (by omega))))
          have : Real.exp 0 < Real.exp (2 * (Real.log (t 0) + Real.log (t 1))) := by
            rw [Real.exp_zero, he]; linarith [hsc.2.1]
          linarith [Real.exp_lt_exp.mp this]
        have hpos_ne : ∀ i j, i ≤ 5 → j ≤ 5 → i ≠ j → 0 < Real.log (t i) + Real.log (t j) := by
          intro i j hi hj hne
          have hle_x : ∀ p q, p ≤ q → q ≤ 5 → Real.log (t p) ≤ Real.log (t q) := fun p q hpq hq => by
            rcases eq_or_lt_of_le hpq with rfl | hlt; exact le_rfl; exact (hx_inc p q hlt hq).le
          rcases lt_or_gt_of_ne hne with h | h
          · linarith [hle_x 0 i (Nat.zero_le _) hi, hle_x 1 j (by omega) hj]
          · linarith [hle_x 0 j (Nat.zero_le _) hj, hle_x 1 i (by omega) hi]
        have hpair_lt : ∀ {p₁ q₁ p₂ q₂ : Nat},
            p₁ < q₁ → p₂ < q₂ → q₁ ≤ 5 → q₂ ≤ 5 →
            p₁ < p₂ → q₁ < q₂ → m ≠ p₁ → m ≠ q₁ → m ≠ p₂ → m ≠ q₂ →
            HypBridge.F (fun i => Real.log (t i)) p₁ q₁ m <
            HypBridge.F (fun i => Real.log (t i)) p₂ q₂ m := by
          intro p₁ q₁ p₂ q₂ hpq1 hpq2 hq1 hq2 hp12 hq12 n1 n2 n3 n4
          set x : Nat → ℝ := fun i => Real.log (t i)
          have h1 := HypBridge.g_strictMonoOn_pos
            (Set.mem_Ici.mpr (hpos_ne p₁ q₁ (by omega) hq1 hpq1.ne).le)
            (Set.mem_Ici.mpr (hpos_ne p₂ q₂ (by omega) hq2 hpq2.ne).le)
            (by linarith [hx_inc p₁ p₂ hp12 (by omega), hx_inc q₁ q₂ hq12 hq2])
          have h2 := HypBridge.g_strictMonoOn_pos
            (Set.mem_Ici.mpr (hpos_ne q₁ m hq1 hm n2.symm).le)
            (Set.mem_Ici.mpr (hpos_ne q₂ m hq2 hm n4.symm).le)
            (by linarith [hx_inc q₁ q₂ hq12 hq2])
          have h3 := HypBridge.g_strictMonoOn_pos
            (Set.mem_Ici.mpr (hpos_ne m p₁ hm (by omega) n1).le)
            (Set.mem_Ici.mpr (hpos_ne m p₂ hm (by omega) n3).le)
            (by linarith [hx_inc p₁ p₂ hp12 (by omega)])
          unfold HypBridge.F; linarith
        have hF_of_sets : ∀ {p q r' s' : Nat},
            p ≠ q → p ≠ m → q ≠ m → r' ≠ s' → r' ≠ m → s' ≠ m →
            p ≤ 5 → q ≤ 5 → r' ≤ 5 → s' ≤ 5 →
            I1 = {p, q, m} → I2 = {r', s', m} →
            HypBridge.F (fun i => Real.log (t i)) p q m = HypBridge.F (fun i => Real.log (t i)) r' s' m := by
          intro p q r' s' npq npm nqm nrs nrm nsm hp hq hr' hs h1eq h2eq
          exact hFRat_eq hp hq hm hr' hs hm npq npm nqm nrs nrm nsm
            (by simpa [h1eq] using hr1) (by simpa [h2eq] using hr2)
        have hcard_I1e : (I1.erase m).card = 2 := by rw [Finset.card_erase_of_mem h1m, hI1c]
        have hcard_I2e : (I2.erase m).card = 2 := by rw [Finset.card_erase_of_mem h2m, hI2c]
        have hI1_sub4 : I1.erase m ⊆ {a, b, c, d} := by rw [← h4, hrest]; exact Finset.subset_union_left
        have hI2_sub4 : I2.erase m ⊆ {a, b, c, d} := by rw [← h4, hrest]; exact Finset.subset_union_right
        have hdisj : Disjoint (I1.erase m) (I2.erase m) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          have hmi : z ∈ I1 ∩ I2 := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz1, Finset.mem_of_mem_erase hz2⟩
          rw [hm_eq, Finset.mem_singleton] at hmi
          exact (Finset.mem_erase.mp hz1).1 hmi
        have hpart : ∀ (x' y' u' v' : Nat),
            I1.erase m = {x', y'} → I2.erase m = {u', v'} →
            I1 = {x', y', m} ∧ I2 = {u', v', m} := by
          intro x' y' u' v' e1 e2
          constructor
          · ext z; by_cases hz : z = m
            · subst hz; simp [h1m]
            · have := congrArg (z ∈ ·) e1; simp [Finset.mem_erase, hz] at this ⊢; exact this
          · ext z; by_cases hz : z = m
            · subst hz; simp [h2m]
            · have := congrArg (z ∈ ·) e2; simp [Finset.mem_erase, hz] at this ⊢; exact this
        have ha_m : a ∈ I1.erase m ∨ a ∈ I2.erase m := by
          have : a ∈ (I1.erase m) ∪ (I2.erase m) := by rw [← hrest, h4]; simp
          exact Finset.mem_union.mp this
        have hcase_in : ∀ (J1 J2 : Finset Nat),
            (J1 = I1.erase m ∧ J2 = I2.erase m ∨ J1 = I2.erase m ∧ J2 = I1.erase m) →
            a ∈ J1 →
            HypBridge.F (fun i => Real.log (t i)) a d m = HypBridge.F (fun i => Real.log (t i)) b c m := by
          intro J1 J2 hsw haJ1
          have hJ1c : J1.card = 2 := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hJ2c : J2.card = 2 := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hJ1s : J1 ⊆ {a, b, c, d} := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hJ2s : J2 ⊆ {a, b, c, d} := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hJd : Disjoint J1 J2 := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdisj; exact hdisj.symm
          have hJu : J1 ∪ J2 = {a, b, c, d} := by
            rw [← h4, hrest]; rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Finset.union_comm ..
          have h1e : (J1.erase a).card = 1 := by rw [Finset.card_erase_of_mem haJ1, hJ1c]
          obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp h1e
          have hw_mem : w' ∈ ({b, c, d} : Finset Nat) := by
            have h1' : w' ∈ J1.erase a := by rw [hw']; simp
            have h2' := hJ1s (Finset.mem_of_mem_erase h1')
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2' ⊢
            rcases h2' with rfl | rfl | rfl | rfl
            · exact absurd rfl (Finset.mem_erase.mp h1').1
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          have hJ1_eq : J1 = {a, w'} := by
            ext z; by_cases hz : z = a
            · subst hz; simp [haJ1]
            · have := congrArg (z ∈ ·) hw'; simp [Finset.mem_erase, hz] at this ⊢; exact this
          have hF_J : ∀ {p q r' s' : Nat}, J1 = {p, q} → J2 = {r', s'} →
              p ≠ q → p ≠ m → q ≠ m → r' ≠ s' → r' ≠ m → s' ≠ m →
              p ≤ 5 → q ≤ 5 → r' ≤ 5 → s' ≤ 5 →
              HypBridge.F (fun i => Real.log (t i)) p q m = HypBridge.F (fun i => Real.log (t i)) r' s' m := by
            intro p q r' s' e1 e2 npq npm nqm nrs nrm nsm hp hq hr' hs
            rcases hsw with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
            · obtain ⟨h1p, h2p⟩ := hpart p q r' s' (hj1.symm.trans e1) (hj2.symm.trans e2)
              exact hF_of_sets npq npm nqm nrs nrm nsm hp hq hr' hs h1p h2p
            · obtain ⟨h1p, h2p⟩ := hpart r' s' p q (hj2.symm.trans e2) (hj1.symm.trans e1)
              exact (hF_of_sets nrs nrm nsm npq npm nqm hr' hs hp hq h1p h2p).symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
          have hJ2_of : ∀ (x y u v : Nat),
              J1 = {x, y} → ({a, b, c, d} : Finset Nat) = {x, y, u, v} →
              u ≠ x → u ≠ y → v ≠ x → v ≠ y → J2 = {u, v} := by
            intro x y u v h1e h4e nux nuy nvx nvy
            have hsub : J2 ⊆ {u, v} := by
              intro z hz
              have hnot : z ≠ x ∧ z ≠ y := by
                have := Finset.disjoint_right.mp hJd hz
                rw [h1e] at this
                exact ⟨fun e => this (by simp [e]), fun e => this (by simp [e])⟩
              have hm4 : z ∈ ({x, y, u, v} : Finset Nat) := by
                rw [← h4e, ← hJu]; exact Finset.mem_union_right _ hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm4 ⊢
              rcases hm4 with rfl | rfl | rfl | rfl
              · exact absurd rfl hnot.1
              · exact absurd rfl hnot.2
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hsup : ({u, v} : Finset Nat) ⊆ J2 := by
              intro z hz
              have hnot : z ∉ J1 := by
                rw [h1e]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl
                · exact fun h => h.elim nux nuy
                · exact fun h => h.elim nvx nvy
              have hmu : z ∈ J1 ∪ J2 := by
                rw [hJu, h4e]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              exact (Finset.mem_union.mp hmu).resolve_left hnot
            exact Finset.Subset.antisymm hsub hsup
          rcases hw_mem with rfl | rfl | rfl
          · have hJ2_eq : J2 = {c, d} := hJ2_of a w' c d hJ1_eq rfl (by omega) (by omega) (by omega) (by omega)
            have heq := hF_J hJ1_eq hJ2_eq hab.ne hma.symm hmb.symm hcd.ne hmc.symm hmd.symm
              (by omega) (by omega) (by omega) hd
            exact absurd heq (hpair_lt hab hcd (by omega) hd (by omega) (by omega) hma hmb hmc hmd).ne
          · have hJ2_eq : J2 = {b, d} := hJ2_of a w' b d hJ1_eq
              (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
              (by omega) (by omega) (by omega) (by omega)
            have heq := hF_J hJ1_eq hJ2_eq (by omega) hma.symm hmc.symm (by omega) hmb.symm hmd.symm
              (by omega) (by omega) (by omega) hd
            exact absurd heq (hpair_lt (by omega) (by omega) (by omega) hd hab hcd hma hmc hmb hmd).ne
          · have hJ2_eq : J2 = {b, c} := hJ2_of a w' b c hJ1_eq
              (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
              (by omega) (by omega) (by omega) (by omega)
            exact hF_J hJ1_eq hJ2_eq (by omega) hma.symm hmd.symm hbc.ne hmb.symm hmc.symm
              (by omega) hd (by omega) (by omega)
        rcases ha_m with ha1 | ha2
        · exact hcase_in (I1.erase m) (I2.erase m) (Or.inl ⟨rfl, rfl⟩) ha1
        · exact hcase_in (I2.erase m) (I1.erase m) (Or.inr ⟨rfl, rfl⟩) ha2
      have hsub4 : ∀ (z : Nat), z ∈ ({x0, x1, x2, x3, x4} : Finset Nat) →
          S5.erase z = ({x0, x1, x2, x3, x4} : Finset Nat).erase z := by
        intro z _; rw [← hS5_list, hl]; simp
      have hx4_le : x4 ≤ 5 := by
        have : x4 ∈ S5 := by rw [← hS5_list, hl]; simp
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase this))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
      rcases hm_mem with h | h | h | h | h
      · refine ⟨(x1, x2, x3, x4, x0), by rw [Erdos827SameBranch.opts, hl]; simp, ?_⟩
        dsimp only; rw [← h]
        exact hpair_eq h12 h23 h34 hx4_le (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [h, hsub4 x0 (by simp)]; ext z; simp; omega)
      · refine ⟨(x0, x2, x3, x4, x1), by rw [Erdos827SameBranch.opts, hl]; simp, ?_⟩
        dsimp only; rw [← h]
        exact hpair_eq (by omega) h23 h34 hx4_le (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [h, hsub4 x1 (by simp)]; ext z; simp; omega)
      · refine ⟨(x0, x1, x3, x4, x2), by rw [Erdos827SameBranch.opts, hl]; simp, ?_⟩
        dsimp only; rw [← h]
        exact hpair_eq h01 (by omega) h34 hx4_le (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [h, hsub4 x2 (by simp)]; ext z; simp; omega)
      · refine ⟨(x0, x1, x2, x4, x3), by rw [Erdos827SameBranch.opts, hl]; simp, ?_⟩
        dsimp only; rw [← h]
        exact hpair_eq h01 h12 (by omega) hx4_le (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [h, hsub4 x3 (by simp)]; ext z; simp; omega)
      · refine ⟨(x0, x1, x2, x3, x4), by rw [Erdos827SameBranch.opts, hl]; simp, ?_⟩
        dsimp only; rw [← h]
        exact hpair_eq h01 h12 h23 (by omega) (by rw [h]; exact hx4_le) (by omega) (by omega) (by omega) (by omega)
          (by rw [h, hsub4 x4 (by simp)]; ext z; simp; omega)
  exact HypBridge.same_branch_real_impossible t ht_pos ht_inc hd1' hd2' hbad


private structure Sim2 where
  map : ℝ² → ℝ²
  inv : ℝ² → ℝ²
  left_inv : ∀ p, inv (map p) = p
  right_inv : ∀ p, map (inv p) = p
  scale : ℝ
  scale_pos : 0 < scale
  dist_eq : ∀ p q, dist (map p) (map q) = scale * dist p q
  affine_eq : ∀ p q : ℝ², ∀ t : ℝ, map (t • (q - p) + p) = t • (map q - map p) + map p
  collinear_iff : ∀ s : Set ℝ², Collinear ℝ (map '' s) ↔ Collinear ℝ s

private lemma Sim2.inj (φ : Sim2) : Function.Injective φ.map :=
  Function.LeftInverse.injective φ.left_inv

private lemma Sim2.onCircle_iff (φ : Sim2) (s : Set ℝ²) (r : ℝ) :
    (∃ c : ℝ², ∀ p ∈ φ.map '' s, dist p c = φ.scale * r) ↔
    (∃ c : ℝ², ∀ p ∈ s, dist p c = r) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨φ.inv c, fun p hp => ?_⟩
    have h1 := hc (φ.map p) ⟨p, hp, rfl⟩
    have h2 : dist (φ.map p) c = φ.scale * dist p (φ.inv c) := by
      have := φ.dist_eq p (φ.inv c)
      rwa [φ.right_inv] at this
    rw [h2] at h1
    exact mul_left_cancel₀ φ.scale_pos.ne' h1
  · rintro ⟨c, hc⟩
    refine ⟨φ.map c, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [φ.dist_eq, hc p hp]

private lemma Sim2.inGeneralPosition (φ : Sim2) {s : Set ℝ²} (hs : InGeneralPosition s) :
    InGeneralPosition (φ.map '' s) := by
  obtain ⟨hnc, hno⟩ := hs
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz hcol
    have hxy' : x ≠ y := fun e => hxy (by rw [e])
    have hyz' : y ≠ z := fun e => hyz (by rw [e])
    have hxz' : x ≠ z := fun e => hxz (by rw [e])
    have hcol0 : Collinear ℝ ({x, y, z} : Set ℝ²) :=
      (φ.collinear_iff {x, y, z}).mp (by simpa [Set.image_insert_eq, Set.image_singleton] using hcol)
    exact hnc hx hy hz hxy' hyz' hxz' hcol0
  · intro t hts htc ⟨c, r, hcr⟩
    let t0 : Set ℝ² := φ.inv '' t
    have ht0_sub : t0 ⊆ s := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hts hp
      rwa [φ.left_inv]
    have ht0_img : φ.map '' t0 = t := by
      ext p; simp only [t0, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [φ.right_inv]
      · intro hp; exact ⟨φ.inv p, ⟨p, hp, rfl⟩, φ.right_inv p⟩
    have ht0_card : t0.ncard = 4 := by
      rw [← htc, ← ht0_img, Set.ncard_image_of_injective _ φ.inj]
    refine hno t0 ht0_sub ht0_card ⟨φ.inv c, r / φ.scale, fun p hp => ?_⟩
    have h1 := hcr (φ.map p) (ht0_img ▸ ⟨p, hp, rfl⟩)
    have h2 : dist (φ.map p) c = φ.scale * dist p (φ.inv c) := by
      have := φ.dist_eq p (φ.inv c); rwa [φ.right_inv] at this
    rw [h2] at h1
    exact (eq_div_iff_mul_eq φ.scale_pos.ne').mpr (by linarith)

private noncomputable def Sim2.invSim (φ : Sim2) : Sim2 where
  map := φ.inv
  inv := φ.map
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  scale := φ.scale⁻¹
  scale_pos := inv_pos.mpr φ.scale_pos
  dist_eq p q := by
    have := φ.dist_eq (φ.inv p) (φ.inv q)
    rw [φ.right_inv, φ.right_inv] at this
    field_simp [φ.scale_pos.ne']; linarith
  affine_eq p q t := by
    apply φ.inj
    rw [φ.right_inv, φ.affine_eq (φ.inv p) (φ.inv q) t, φ.right_inv, φ.right_inv]
  collinear_iff s := by
    have h := (φ.collinear_iff (φ.inv '' s)).symm
    have heq : φ.map '' (φ.inv '' s) = s := by
      ext p; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [φ.right_inv]
      · intro hp; exact ⟨φ.inv p, ⟨p, hp, rfl⟩, φ.right_inv p⟩
    rwa [heq] at h

private lemma Sim2.pull_rainbow (φ : Sim2) {X : Finset ℝ²} {Y : Finset ℝ²}
    (hYX : Y ⊆ X.image φ.map) (hYc : Y.card = 5) (hYr : HasDistinctCircumradii Y) :
    ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z := by
  let Z := Y.image φ.inv
  have hZX : Z ⊆ X := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hYX hq)
    rw [← he, φ.left_inv]; exact hx
  have hZc : Z.card = 5 := by
    change (Y.image φ.inv).card = 5
    rw [Finset.card_image_of_injOn (fun p _ q _ h => by
      have := congrArg φ.map h; rwa [φ.right_inv, φ.right_inv] at this), hYc]
  have hZr : HasDistinctCircumradii Z := by
    intro T1 hT1 T2 hT2 hc1 hc2 hne r hr1 hr2
    let T1' := T1.image φ.map
    let T2' := T2.image φ.map
    have hsub : ∀ T ⊆ Z, T.image φ.map ⊆ Y := by
      intro T hT p hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hT hz)
      rwa [φ.right_inv]
    have hcard : ∀ T : Finset ℝ², (T.image φ.map).card = T.card := fun T =>
      Finset.card_image_of_injOn (fun p _ q _ h => φ.inj h)
    have hne' : T1' ≠ T2' := by
      intro e
      apply hne
      ext p; constructor
      · intro hp
        have : φ.map p ∈ T2' := e ▸ Finset.mem_image_of_mem φ.map hp
        obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp this
        rwa [← φ.inj heq]
      · intro hp
        have : φ.map p ∈ T1' := e.symm ▸ Finset.mem_image_of_mem φ.map hp
        obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp this
        rwa [← φ.inj heq]
    have hr1' : OnCircleOfRadius T1' (φ.scale * r) := by
      have := (φ.onCircle_iff (T1 : Set ℝ²) r).mpr (by simpa [OnCircleOfRadius] using hr1)
      simpa [OnCircleOfRadius, T1', Finset.coe_image] using this
    have hr2' : OnCircleOfRadius T2' (φ.scale * r) := by
      have := (φ.onCircle_iff (T2 : Set ℝ²) r).mpr (by simpa [OnCircleOfRadius] using hr2)
      simpa [OnCircleOfRadius, T2', Finset.coe_image] using this
    exact hYr T1' (hsub T1 hT1) T2' (hsub T2 hT2) (by rw [hcard, hc1]) (by rw [hcard, hc2])
      hne' (φ.scale * r) hr1' hr2'
  exact ⟨Z, hZX, hZc, hZr⟩

private lemma collinear_of_affine_iff (f : ℝ² → ℝ²) (hf : ∀ p q r : ℝ², ∀ t : ℝ,
    f (t • (q - p) + p) = t • (f q - f p) + f p)
    (g : ℝ² → ℝ²) (hg : ∀ p q r : ℝ², ∀ t : ℝ,
    g (t • (q - p) + p) = t • (g q - g p) + g p)
    (hl : ∀ p, g (f p) = p) (hr : ∀ p, f (g p) = p) (s : Set ℝ²) :
    Collinear ℝ (f '' s) ↔ Collinear ℝ s := by
  constructor
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p0, v, hv⟩ := hcol
    by_cases hne : s.Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      obtain ⟨r0, hr0⟩ := hv (f p0) ⟨p0, hp0, rfl⟩
      have hgv : ∀ p ∈ s, ∃ r : ℝ, p = r • (g (v + f p0) - p0) + p0 := by
        intro p hp
        obtain ⟨rp, hrp⟩ := hv (f p) ⟨p, hp, rfl⟩
        refine ⟨rp - r0, ?_⟩
        have hdiff : f p = (rp - r0) • ((v + f p0) - f p0) + f p0 := by
          rw [hrp, hr0]; simp [vadd_eq_add, sub_smul]; abel
        have := congrArg g hdiff
        rw [hl, hg (f p0) (v + f p0) (f p0) (rp - r0), hl] at this
        exact this
      exact ⟨p0, g (v + f p0) - p0, fun p hp => by
        obtain ⟨r, hr'⟩ := hgv p hp
        exact ⟨r, by simpa [vadd_eq_add] using hr'⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact collinear_empty ℝ ℝ²
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨q0, v, hv⟩ := hcol
    by_cases hne : s.Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      obtain ⟨r0, hr0⟩ := hv p0 hp0
      refine ⟨f p0, f (v + p0) - f p0, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨rp, hrp⟩ := hv p hp
      refine ⟨rp - r0, ?_⟩
      have hdiff : p = (rp - r0) • ((v + p0) - p0) + p0 := by
        rw [hrp, hr0]; simp [vadd_eq_add, sub_smul]; abel
      have := congrArg f hdiff
      rw [hf p0 (v + p0) p0 (rp - r0)] at this
      simpa [vadd_eq_add] using this
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]; exact collinear_empty ℝ ℝ²

/-- Build a `Sim2` from translation by `-m`, rotation by `(-cs, sn)` with `cs² + sn² = 1`,
and positive scaling by `s > 0`. -/
private noncomputable def mkSim2 (m : ℝ²) (cs sn s : ℝ) (hunit : cs^2 + sn^2 = 1) (hs : 0 < s) : Sim2 :=
  let fwd : ℝ² → ℝ² := fun p =>
    let x := p 0 - m 0; let y := p 1 - m 1
    !₂[s * (cs * x + sn * y), s * (-sn * x + cs * y)]
  let bwd : ℝ² → ℝ² := fun q =>
    let x := q 0 / s; let y := q 1 / s
    !₂[cs * x - sn * y + m 0, sn * x + cs * y + m 1]
  have hl : ∀ p, bwd (fwd p) = p := by
    intro p; ext i; fin_cases i
    · change cs * (s * (cs * (p 0 - m 0) + sn * (p 1 - m 1)) / s) -
             sn * (s * (-sn * (p 0 - m 0) + cs * (p 1 - m 1)) / s) + m 0 = p 0
      field_simp [hs.ne']; linear_combination (p 0 - m 0) * hunit
    · change sn * (s * (cs * (p 0 - m 0) + sn * (p 1 - m 1)) / s) +
             cs * (s * (-sn * (p 0 - m 0) + cs * (p 1 - m 1)) / s) + m 1 = p 1
      field_simp [hs.ne']; linear_combination (p 1 - m 1) * hunit
  have hr : ∀ q, fwd (bwd q) = q := by
    intro q; ext i; fin_cases i
    · change s * (cs * (cs * (q 0 / s) - sn * (q 1 / s) + m 0 - m 0) +
                  sn * (sn * (q 0 / s) + cs * (q 1 / s) + m 1 - m 1)) = q 0
      field_simp [hs.ne']; linear_combination q 0 * hunit
    · change s * (-sn * (cs * (q 0 / s) - sn * (q 1 / s) + m 0 - m 0) +
                  cs * (sn * (q 0 / s) + cs * (q 1 / s) + m 1 - m 1)) = q 1
      field_simp [hs.ne']; linear_combination q 1 * hunit
  { map := fwd
    inv := bwd
    left_inv := hl
    right_inv := hr
    scale := s
    scale_pos := hs
    dist_eq := fun p q => by
      have hsq : dist (fwd p) (fwd q) ^ 2 = (s * dist p q) ^ 2 := by
        rw [dist_sq_eq, mul_pow, dist_sq_eq]
        simp only [fwd, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination s^2 * ((p 0 - q 0)^2 + (p 1 - q 1)^2) * hunit
      have hnn1 : 0 ≤ dist (fwd p) (fwd q) := dist_nonneg
      have hnn2 : 0 ≤ s * dist p q := mul_nonneg hs.le dist_nonneg
      nlinarith [sq_nonneg (dist (fwd p) (fwd q) - s * dist p q), hsq, hnn1, hnn2]
    affine_eq := fun p q t => by
      ext i; fin_cases i
      · change s * (cs * ((t * (q 0 - p 0) + p 0) - m 0) + sn * ((t * (q 1 - p 1) + p 1) - m 1)) =
               t * (s * (cs * (q 0 - m 0) + sn * (q 1 - m 1)) - s * (cs * (p 0 - m 0) + sn * (p 1 - m 1))) +
               s * (cs * (p 0 - m 0) + sn * (p 1 - m 1)); ring
      · change s * (-sn * ((t * (q 0 - p 0) + p 0) - m 0) + cs * ((t * (q 1 - p 1) + p 1) - m 1)) =
               t * (s * (-sn * (q 0 - m 0) + cs * (q 1 - m 1)) - s * (-sn * (p 0 - m 0) + cs * (p 1 - m 1))) +
               s * (-sn * (p 0 - m 0) + cs * (p 1 - m 1)); ring
    collinear_iff := collinear_of_affine_iff fwd
      (fun p q _ t => by
        ext i; fin_cases i
        · change s * (cs * ((t * (q 0 - p 0) + p 0) - m 0) + sn * ((t * (q 1 - p 1) + p 1) - m 1)) =
                 t * (s * (cs * (q 0 - m 0) + sn * (q 1 - m 1)) - s * (cs * (p 0 - m 0) + sn * (p 1 - m 1))) +
                 s * (cs * (p 0 - m 0) + sn * (p 1 - m 1)); ring
        · change s * (-sn * ((t * (q 0 - p 0) + p 0) - m 0) + cs * ((t * (q 1 - p 1) + p 1) - m 1)) =
                 t * (s * (-sn * (q 0 - m 0) + cs * (q 1 - m 1)) - s * (-sn * (p 0 - m 0) + cs * (p 1 - m 1))) +
                 s * (-sn * (p 0 - m 0) + cs * (p 1 - m 1)); ring)
      bwd
      (fun p q _ t => by
        ext i; fin_cases i
        · change cs * ((t * (q 0 - p 0) + p 0) / s) - sn * ((t * (q 1 - p 1) + p 1) / s) + m 0 =
                 t * ((cs * (q 0 / s) - sn * (q 1 / s) + m 0) - (cs * (p 0 / s) - sn * (p 1 / s) + m 0)) +
                 (cs * (p 0 / s) - sn * (p 1 / s) + m 0); field_simp [hs.ne']; ring
        · change sn * ((t * (q 0 - p 0) + p 0) / s) + cs * ((t * (q 1 - p 1) + p 1) / s) + m 1 =
                 t * ((sn * (q 0 / s) + cs * (q 1 / s) + m 1) - (sn * (p 0 / s) + cs * (p 1 / s) + m 1)) +
                 (sn * (p 0 / s) + cs * (p 1 / s) + m 1); field_simp [hs.ne']; ring)
      hl hr }

private noncomputable def swapSim2 : Sim2 :=
  let f : ℝ² → ℝ² := fun p => !₂[p 1, p 0]
  have hi : ∀ p, f (f p) = p := fun p => by ext i; fin_cases i <;> simp [f]
  { map := f, inv := f, left_inv := hi, right_inv := hi, scale := 1, scale_pos := zero_lt_one,
    dist_eq := fun p q => by
      have : dist (f p) (f q) ^ 2 = dist p q ^ 2 := by
        rw [dist_sq_eq, dist_sq_eq]; simp [f]; ring
      rw [one_mul]; nlinarith [dist_nonneg (x := f p) (y := f q), dist_nonneg (x := p) (y := q)]
    affine_eq := fun p q t => by ext i; fin_cases i <;> simp [f]
    collinear_iff := collinear_of_affine_iff f
      (fun p q _ t => by ext i; fin_cases i <;> simp [f])
      f
      (fun p q _ t => by ext i; fin_cases i <;> simp [f])
      hi hi }

private noncomputable def negSim2 : Sim2 :=
  let f : ℝ² → ℝ² := fun p => !₂[-p 0, -p 1]
  have hi : ∀ p, f (f p) = p := fun p => by ext i; fin_cases i <;> simp [f]
  { map := f, inv := f, left_inv := hi, right_inv := hi, scale := 1, scale_pos := zero_lt_one,
    dist_eq := fun p q => by
      have : dist (f p) (f q) ^ 2 = dist p q ^ 2 := by
        rw [dist_sq_eq, dist_sq_eq]; simp [f]; ring
      rw [one_mul]; nlinarith [dist_nonneg (x := f p) (y := f q), dist_nonneg (x := p) (y := q)]
    affine_eq := fun p q t => by ext i; fin_cases i <;> (simp [f]; ring)
    collinear_iff := collinear_of_affine_iff f
      (fun p q _ t => by ext i; fin_cases i <;> (simp [f]; ring))
      f
      (fun p q _ t => by ext i; fin_cases i <;> (simp [f]; ring))
      hi hi }

private def Sim2.comp (ψ φ : Sim2) : Sim2 where
  map := ψ.map ∘ φ.map
  inv := φ.inv ∘ ψ.inv
  left_inv p := by simp [ψ.left_inv, φ.left_inv]
  right_inv p := by simp [φ.right_inv, ψ.right_inv]
  scale := ψ.scale * φ.scale
  scale_pos := mul_pos ψ.scale_pos φ.scale_pos
  dist_eq p q := by simp only [Function.comp_apply, ψ.dist_eq, φ.dist_eq]; ring
  affine_eq p q t := by
    simp only [Function.comp_apply, φ.affine_eq, ψ.affine_eq]
  collinear_iff s := by
    rw [Set.image_comp, ψ.collinear_iff, φ.collinear_iff]

private lemma exists_hyperbola_sim (a b : ℝ²) (hab : a ≠ b) (q : Option ℝ)
    (T : Finset ℝ²) (hTcard : T.card = 5)
    (hcol : ∀ s ⊆ (T : Set ℝ²), s.ncard = 3 → ¬ Collinear ℝ s)
    (hdir : ∀ z ∈ T,
      (let u := (z 0 - a 0) * (z 0 - b 0) - (z 1 - a 1) * (z 1 - b 1)
       let v := (z 0 - a 0) * (z 1 - b 1) + (z 1 - a 1) * (z 0 - b 0)
       if u = 0 then (none : Option ℝ) else some (v / u)) = q) :
    ∃ (φ : Sim2) (u : ℝ), 0 < u ∧ φ.map a = P u ∧ φ.map b = P (-u) ∧
      ∀ z ∈ T, ∃ t : ℝ, t ≠ 0 ∧ φ.map z = P t := by
  set m : ℝ² := !₂[(a 0 + b 0) / 2, (a 1 + b 1) / 2]
  -- Pick rotation angle `2θ` so `Im(e^{-2iθ} (z-a)(z-b)) = 0`
  have ⟨c2, s2, hcs2, hrot⟩ : ∃ c2 s2 : ℝ, c2^2 + s2^2 = 1 ∧
      ∀ z ∈ T,
        let w0 := z 0 - m 0; let w1 := z 1 - m 1
        let h0 := a 0 - m 0; let h1 := a 1 - m 1
        c2 * (2 * w0 * w1) - s2 * (w0^2 - w1^2) =
        c2 * (2 * h0 * h1) - s2 * (h0^2 - h1^2) := by
    cases q with
    | none =>
      refine ⟨0, 1, by norm_num, fun z hz => ?_⟩
      have hd := hdir z hz
      simp only [ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at hd
      simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hd]
    | some k =>
      set d : ℝ := Real.sqrt (1 + k^2)
      have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
      have hd_sq : d^2 = 1 + k^2 := Real.sq_sqrt (by positivity)
      refine ⟨1 / d, k / d, by field_simp [hd_pos.ne']; linarith [hd_sq], fun z hz => ?_⟩
      have hd := hdir z hz
      simp only at hd
      by_cases hu : (z 0 - a 0) * (z 0 - b 0) - (z 1 - a 1) * (z 1 - b 1) = 0
      · simp [hu] at hd
      · simp only [hu, ↓reduceIte, Option.some.injEq] at hd
        have hvu : (z 0 - a 0) * (z 1 - b 1) + (z 1 - a 1) * (z 0 - b 0) =
            k * ((z 0 - a 0) * (z 0 - b 0) - (z 1 - a 1) * (z 1 - b 1)) :=
          (div_eq_iff hu).mp hd
        have hid : (2 * (z 0 - m 0) * (z 1 - m 1) - 2 * (a 0 - m 0) * (a 1 - m 1)) -
            k * (((z 0 - m 0)^2 - (z 1 - m 1)^2) - ((a 0 - m 0)^2 - (a 1 - m 1)^2)) =
            ((z 0 - a 0) * (z 1 - b 1) + (z 1 - a 1) * (z 0 - b 0)) -
            k * ((z 0 - a 0) * (z 0 - b 0) - (z 1 - a 1) * (z 1 - b 1)) := by
          simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have hzero : (2 * (z 0 - m 0) * (z 1 - m 1) - 2 * (a 0 - m 0) * (a 1 - m 1)) -
            k * (((z 0 - m 0)^2 - (z 1 - m 1)^2) - ((a 0 - m 0)^2 - (a 1 - m 1)^2)) = 0 := by
          rw [hid, hvu, sub_self]
        dsimp only
        field_simp [hd_pos.ne']; linarith
  -- Half-angle `(cs, sn)` with `cs² + sn² = 1`, `cs² - sn² = c2`, `2 cs sn = s2`
  have ⟨cs, sn, hcs_unit, hcs_eq, hsn_eq⟩ : ∃ cs sn : ℝ, cs^2 + sn^2 = 1 ∧ cs^2 - sn^2 = c2 ∧ 2 * cs * sn = s2 := by
    have hc_le : |c2| ≤ 1 := by
      have : c2^2 ≤ 1 := by nlinarith [sq_nonneg s2]
      exact abs_le_of_sq_le_sq (by simpa using this) (by norm_num)
    have hp1 : 0 ≤ (1 + c2) / 2 := by linarith [(abs_le.mp hc_le).1]
    have hp2 : 0 ≤ (1 - c2) / 2 := by linarith [(abs_le.mp hc_le).2]
    let cs0 := Real.sqrt ((1 + c2) / 2)
    let sn0 := if 0 ≤ s2 then Real.sqrt ((1 - c2) / 2) else -Real.sqrt ((1 - c2) / 2)
    refine ⟨cs0, sn0, ?_, ?_, ?_⟩
    · simp only [cs0, sn0]; split_ifs <;> nlinarith [Real.sq_sqrt hp1, Real.sq_sqrt hp2]
    · simp only [cs0, sn0]; split_ifs <;> nlinarith [Real.sq_sqrt hp1, Real.sq_sqrt hp2]
    · have hsq : (2 * cs0 * sn0)^2 = s2^2 := by
        simp only [cs0, sn0]
        split_ifs
        · calc (2 * Real.sqrt ((1 + c2) / 2) * Real.sqrt ((1 - c2) / 2))^2
              = 4 * (Real.sqrt ((1 + c2) / 2)^2) * (Real.sqrt ((1 - c2) / 2)^2) := by ring
            _ = 4 * ((1 + c2) / 2) * ((1 - c2) / 2) := by rw [Real.sq_sqrt hp1, Real.sq_sqrt hp2]
            _ = 1 - c2^2 := by ring
            _ = s2^2 := by linarith
        · calc (2 * Real.sqrt ((1 + c2) / 2) * (-Real.sqrt ((1 - c2) / 2)))^2
              = 4 * (Real.sqrt ((1 + c2) / 2)^2) * (Real.sqrt ((1 - c2) / 2)^2) := by ring
            _ = 4 * ((1 + c2) / 2) * ((1 - c2) / 2) := by rw [Real.sq_sqrt hp1, Real.sq_sqrt hp2]
            _ = 1 - c2^2 := by ring
            _ = s2^2 := by linarith
      by_cases hs0 : 0 ≤ s2
      · have hnn : 0 ≤ 2 * cs0 * sn0 := by simp only [cs0, sn0, hs0, ↓reduceIte]; positivity
        nlinarith [sq_nonneg (2 * cs0 * sn0 - s2)]
      · have hnp : 2 * cs0 * sn0 ≤ 0 := by
          simp only [cs0, sn0, hs0, ↓reduceIte]
          have : 0 ≤ 2 * Real.sqrt ((1 + c2) / 2) * Real.sqrt ((1 - c2) / 2) := by positivity
          linarith
        nlinarith [sq_nonneg (2 * cs0 * sn0 - s2)]
  -- Rotate by `(cs, sn)`: product `x' * y' = const` on `T ∪ {a, b}`
  let rot0 := mkSim2 m cs sn 1 hcs_unit zero_lt_one
  let K : ℝ := (rot0.map a 0) * (rot0.map a 1)
  have hprod_id : ∀ z : ℝ²,
      2 * (rot0.map z 0) * (rot0.map z 1) =
      c2 * (2 * (z 0 - m 0) * (z 1 - m 1)) - s2 * ((z 0 - m 0)^2 - (z 1 - m 1)^2) := by
    intro z
    simp only [rot0, mkSim2, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [← hcs_eq, ← hsn_eq]; ring
  have hK_eq : ∀ z ∈ T, (rot0.map z 0) * (rot0.map z 1) = K := by
    intro z hz
    have h1 := hprod_id z
    have h2 := hprod_id a
    have h3 := hrot z hz
    linarith
  have hK_ne : K ≠ 0 := by
    intro hK0
    let T0 := T.filter (fun z => rot0.map z 0 = 0)
    let T1 := T.filter (fun z => rot0.map z 1 = 0)
    have hcov : T = T0 ∪ T1 := by
      ext z; simp only [T0, T1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz
        have := hK_eq z hz; rw [hK0] at this
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have h3 : 3 ≤ T0.card ∨ 3 ≤ T1.card := by
      have := Finset.card_union_le T0 T1
      rw [← hcov, hTcard] at this; omega
    have hbad_axis : ∀ (S : Finset ℝ²), S ⊆ T → 3 ≤ S.card →
        ((∀ z ∈ S, rot0.map z 0 = 0) ∨ (∀ z ∈ S, rot0.map z 1 = 0)) → False := by
      intro S hST hSc hax
      obtain ⟨S3, hS3S, hS3c⟩ := Finset.exists_subset_card_eq hSc
      have hcol3 : Collinear ℝ (rot0.map '' (S3 : Set ℝ²)) := by
        rcases hax with hx0 | hy0
        · rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨0, !₂[0, 1], ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          exact ⟨rot0.map z 1, by ext i; fin_cases i <;> simp [hx0 z (hS3S hz), vadd_eq_add]⟩
        · rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨0, !₂[1, 0], ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          exact ⟨rot0.map z 0, by ext i; fin_cases i <;> simp [hy0 z (hS3S hz), vadd_eq_add]⟩
      exact hcol (S3 : Set ℝ²) (Finset.coe_subset.mpr (hS3S.trans hST))
        (by rw [Set.ncard_coe_finset, hS3c]) ((rot0.collinear_iff _).mp hcol3)
    rcases h3 with h | h
    · exact hbad_axis T0 (Finset.filter_subset _ _) h (Or.inl fun z hz => (Finset.mem_filter.mp hz).2)
    · exact hbad_axis T1 (Finset.filter_subset _ _) h (Or.inr fun z hz => (Finset.mem_filter.mp hz).2)
  -- Rotate by π/2 if K < 0, then scale by `1 / √|K|` so `x * y = 1`.
  have ⟨φ1, hφ1⟩ : ∃ φ1 : Sim2, φ1.map b = !₂[-φ1.map a 0, -φ1.map a 1] ∧
      φ1.map a 0 * φ1.map a 1 = 1 ∧ ∀ z ∈ T, φ1.map z 0 * φ1.map z 1 = 1 := by
    have hba : rot0.map b = !₂[-rot0.map a 0, -rot0.map a 1] := by
      ext i; fin_cases i <;> (simp only [rot0, mkSim2, m, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
    by_cases hKp : 0 < K
    · let s := (Real.sqrt K)⁻¹
      have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hKp)
      let sc := mkSim2 0 1 0 s (by norm_num) hs
      refine ⟨sc.comp rot0, ?_, ?_, ?_⟩
      · simp only [Sim2.comp, Function.comp_apply, sc, mkSim2, hba, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
        ext i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      · simp only [Sim2.comp, Function.comp_apply, sc, mkSim2, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
        have hs2 : s^2 = K⁻¹ := by simp only [s, inv_pow, Real.sq_sqrt hKp.le]
        have : s * (1 * (rot0.map a 0 - 0) + 0 * (rot0.map a 1 - 0)) *
               (s * (-0 * (rot0.map a 0 - 0) + 1 * (rot0.map a 1 - 0))) = s^2 * K := by ring
        rw [this, hs2, inv_mul_cancel₀ hKp.ne']
      · intro z hz
        simp only [Sim2.comp, Function.comp_apply, sc, mkSim2, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
        have hs2 : s^2 = K⁻¹ := by simp only [s, inv_pow, Real.sq_sqrt hKp.le]
        have hzK := hK_eq z hz
        have : s * (1 * (rot0.map z 0 - 0) + 0 * (rot0.map z 1 - 0)) *
               (s * (-0 * (rot0.map z 0 - 0) + 1 * (rot0.map z 1 - 0))) = s^2 * K := by
          rw [← hzK]; ring
        rw [this, hs2, inv_mul_cancel₀ hKp.ne']
    · have hKn : 0 < -K := by linarith [lt_of_le_of_ne (not_lt.mp hKp) hK_ne]
      let s := (Real.sqrt (-K))⁻¹
      have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hKn)
      let sc := mkSim2 0 0 1 s (by norm_num) hs
      refine ⟨sc.comp rot0, ?_, ?_, ?_⟩
      · simp only [Sim2.comp, Function.comp_apply, sc, mkSim2, hba, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
        ext i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      · simp only [Sim2.comp, Function.comp_apply, sc, mkSim2, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
        have hs2 : s^2 = (-K)⁻¹ := by simp only [s, inv_pow, Real.sq_sqrt hKn.le]
        have : s * (0 * (rot0.map a 0 - 0) + 1 * (rot0.map a 1 - 0)) *
               (s * (-1 * (rot0.map a 0 - 0) + 0 * (rot0.map a 1 - 0))) = s^2 * (-K) := by ring
        rw [this, hs2, inv_mul_cancel₀ hKn.ne']
      · intro z hz
        simp only [Sim2.comp, Function.comp_apply, sc, mkSim2, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
        have hs2 : s^2 = (-K)⁻¹ := by simp only [s, inv_pow, Real.sq_sqrt hKn.le]
        have hzK := hK_eq z hz
        have : s * (0 * (rot0.map z 0 - 0) + 1 * (rot0.map z 1 - 0)) *
               (s * (-1 * (rot0.map z 0 - 0) + 0 * (rot0.map z 1 - 0))) = s^2 * (-K) := by
          rw [← hzK]; ring
        rw [this, hs2, inv_mul_cancel₀ hKn.ne']
  obtain ⟨hba1, ha1, hT1⟩ := hφ1
  have hu_ne : φ1.map a 0 ≠ 0 := fun h => by rw [h, zero_mul] at ha1; norm_num at ha1
  have htoP : ∀ p : ℝ², p 0 * p 1 = 1 → p 0 ≠ 0 ∧ p = P (p 0) := by
    intro p hp
    have h0 : p 0 ≠ 0 := fun h => by rw [h, zero_mul] at hp; norm_num at hp
    refine ⟨h0, ?_⟩
    ext i; fin_cases i
    · simp [P]
    · simp only [P, Matrix.cons_val_one]
      exact (eq_inv_of_mul_eq_one_right hp)
  by_cases hup : 0 < φ1.map a 0
  · refine ⟨φ1, φ1.map a 0, hup, (htoP _ ha1).2, ?_, fun z hz => ?_⟩
    · rw [hba1]; ext i; fin_cases i <;> simp [P, (eq_inv_of_mul_eq_one_right ha1)]
    · exact ⟨φ1.map z 0, (htoP _ (hT1 z hz)).1, (htoP _ (hT1 z hz)).2⟩
  · let φ2 := negSim2.comp φ1
    have hu2 : 0 < φ2.map a 0 := by
      simp only [φ2, Sim2.comp, Function.comp_apply, negSim2, Matrix.cons_val_zero]
      linarith [lt_of_le_of_ne (not_lt.mp hup) hu_ne]
    refine ⟨φ2, φ2.map a 0, hu2, ?_, ?_, fun z hz => ?_⟩
    · have ha2 : φ2.map a 0 * φ2.map a 1 = 1 := by
        simp only [φ2, Sim2.comp, Function.comp_apply, negSim2, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [ha1]
      exact (htoP _ ha2).2
    · simp only [φ2, Sim2.comp, Function.comp_apply, negSim2, hba1, Matrix.cons_val_zero, Matrix.cons_val_one]
      ext i; fin_cases i <;> simp [P, eq_inv_of_mul_eq_one_right ha1]
    · have hz2 : φ2.map z 0 * φ2.map z 1 = 1 := by
        simp only [φ2, Sim2.comp, Function.comp_apply, negSim2, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [hT1 z hz]
      exact ⟨φ2.map z 0, (htoP _ hz2).1, (htoP _ hz2).2⟩


namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R4_H1_R1

/-- The `4 + 1` mixed-branch case on the canonical rectangular hyperbola `P(t) = (t, t⁻¹)`:
anchors `P(u), P(-u)` (`u > 0`) form a shortest chord of the 7-point set, all 5 third points
lie on the side `{t > u} ∪ {-u < t < 0}`, four have `t > u` and one has `-u < t < 0`. -/
def H1 : Prop := ∀ (u : ℝ) (ts : Fin 5 → ℝ),
  let P : ℝ → ℝ² := fun t => !₂[t, t⁻¹]
  let S7 : Finset ℝ² := {P u, P (-u)} ∪ Finset.univ.image (fun i => P (ts i))
  0 < u →
  Function.Injective ts →
  (∀ i, ts i > u ∨ (-u < ts i ∧ ts i < 0)) →
  InGeneralPosition (S7 : Set ℝ²) →
  (∀ p ∈ S7, ∀ q ∈ S7, p ≠ q → dist (P u) (P (-u)) ≤ dist p q) →
  (Finset.univ.filter (fun i => 0 < ts i)).card = 4 →
  (Finset.univ.filter (fun i => ts i < 0)).card = 1 →
  ∃ Y ⊆ S7, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- The `3 + 2` mixed-branch case on the canonical rectangular hyperbola `P(t) = (t, t⁻¹)`:
anchors `P(u), P(-u)` (`u > 0`) form a shortest chord of the 7-point set, all 5 third points
lie on the side `{t > u} ∪ {-u < t < 0}`, three have `t > u` and two have `-u < t < 0`. -/
def H2 : Prop := ∀ (u : ℝ) (ts : Fin 5 → ℝ),
  let P : ℝ → ℝ² := fun t => !₂[t, t⁻¹]
  let S7 : Finset ℝ² := {P u, P (-u)} ∪ Finset.univ.image (fun i => P (ts i))
  0 < u →
  Function.Injective ts →
  (∀ i, ts i > u ∨ (-u < ts i ∧ ts i < 0)) →
  InGeneralPosition (S7 : Set ℝ²) →
  (∀ p ∈ S7, ∀ q ∈ S7, p ≠ q → dist (P u) (P (-u)) ≤ dist p q) →
  (Finset.univ.filter (fun i => 0 < ts i)).card = 3 →
  (Finset.univ.filter (fun i => ts i < 0)).card = 2 →
  ∃ Y ⊆ S7, Y.card = 5 ∧ HasDistinctCircumradii Y

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R4.H1 := by
  intro h41 h32
  intro X a b S T side dir hXc hgp haX hbX hab hmin hSX hSab hSc hside hbase hTS hTc hdir _heq
  have hTX : T ⊆ X := hTS.trans hSX
  have hcolT : ∀ s ⊆ (T : Set ℝ²), s.ncard = 3 → ¬ Collinear ℝ s := by
    intro s hs hsc hcol
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.ncard_eq_three.mp hsc
    exact hgp.1 (hTX (hs (by simp))) (hTX (hs (by simp))) (hTX (hs (by simp))) hxy hyz hxz hcol
  obtain ⟨q, hq⟩ := hdir
  obtain ⟨φ₀, u₀, hu₀, hfa₀, hfb₀, hfT₀⟩ := exists_hyperbola_sim a b hab q T hTc hcolT hq
  -- All 5 points lie on one strict side of `P u₀, P (-u₀)`.
  -- Check `side_P (t) = t/u - u/t` has constant sign on `T`.
  have hdet_ne : ∀ z ∈ T,
      let t := φ₀.map z 0
      t / u₀ - u₀ / t ≠ 0 := by
    intro z hz
    obtain ⟨t, ht0, htz⟩ := hfT₀ z hz
    have hte : φ₀.map z 0 = t := by rw [htz]; simp [P]
    dsimp only
    intro h0
    rw [hte] at h0
    have ht_sq : t ^ 2 = u₀ ^ 2 := by
      field_simp [hu₀.ne', ht0] at h0; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht_sq with rfl | rfl
    · exact (hSab z (hTS hz)).1 (φ₀.inj (hfa₀.trans htz.symm))
    · exact (hSab z (hTS hz)).2 (φ₀.inj (hfb₀.trans htz.symm))
  -- Normalize side to `t / u - u / t > 0` by applying `swapSim2` if needed.
  have hside_const : (∀ z ∈ T, 0 < φ₀.map z 0 / u₀ - u₀ / φ₀.map z 0) ∨
      (∀ z ∈ T, φ₀.map z 0 / u₀ - u₀ / φ₀.map z 0 < 0) := by
    -- Pick a linear functional distinguishing the two sides: `z ↦ (b - a) × (z - a)`
    -- Under any `Sim2`, it is multiplied by a nonzero constant `±scale²`.
    -- We don't even need the sign formula directly — just test at one point `z₀ ∈ T`!
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨z1, hz1, h1⟩, ⟨z2, hz2, h2⟩⟩ := hboth
    have h1' : φ₀.map z1 0 / u₀ - u₀ / φ₀.map z1 0 < 0 := lt_of_le_of_ne h1 (hdet_ne z1 hz1)
    have h2' : 0 < φ₀.map z2 0 / u₀ - u₀ / φ₀.map z2 0 := lt_of_le_of_ne h2 (hdet_ne z2 hz2).symm
    -- Show that the segment from `φ₀.map z1` to `φ₀.map z2` crosses line `P u₀, P (-u₀)`,
    -- contradicting that `z1, z2` lie on the same open side of line `a, b`!
    set L : ℝ² → ℝ := fun p => (p 1 - (P u₀) 1) * ((P (-u₀)) 0 - (P u₀) 0) - (p 0 - (P u₀) 0) * ((P (-u₀)) 1 - (P u₀) 1)
    have hL_P : ∀ t : ℝ, t ≠ 0 → L (P t) = 2 * (t / u₀ - u₀ / t) := by
      intro t ht; simp only [L, P, Matrix.cons_val_zero, Matrix.cons_val_one, inv_neg]; field_simp [hu₀.ne', ht]; ring
    obtain ⟨t1, ht1, hzt1⟩ := hfT₀ z1 hz1
    obtain ⟨t2, ht2, hzt2⟩ := hfT₀ z2 hz2
    have hL1 : L (φ₀.map z1) < 0 := by rw [hzt1, hL_P t1 ht1]; rw [hzt1] at h1'; simp [P] at h1'; linarith
    have hL2 : 0 < L (φ₀.map z2) := by rw [hzt2, hL_P t2 ht2]; rw [hzt2] at h2'; simp [P] at h2'; linarith
    have hden_pos : 0 < L (φ₀.map z2) - L (φ₀.map z1) := by linarith
    let lam : ℝ := -L (φ₀.map z1) / (L (φ₀.map z2) - L (φ₀.map z1))
    have hlam0 : 0 < lam := div_pos (by linarith) hden_pos
    have hlam1 : lam < 1 := (div_lt_one hden_pos).mpr (by linarith)
    let p : ℝ² := lam • (φ₀.map z2 - φ₀.map z1) + φ₀.map z1
    have hLp : L p = 0 := by
      have hp0 : p 0 = lam * (φ₀.map z2 0 - φ₀.map z1 0) + φ₀.map z1 0 := rfl
      have hp1 : p 1 = lam * (φ₀.map z2 1 - φ₀.map z1 1) + φ₀.map z1 1 := rfl
      have hlin : L p = lam * L (φ₀.map z2) + (1 - lam) * L (φ₀.map z1) := by
        simp only [L, hp0, hp1]; ring
      rw [hlin]
      simp only [lam]
      field_simp [hden_pos.ne']; ring
    have hcol_p : Collinear ℝ ({P u₀, P (-u₀), p} : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨P u₀, P (-u₀) - P u₀, ?_⟩
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · exact ⟨1, by simp [vadd_eq_add]⟩
      · refine ⟨(p 0 - P u₀ 0) / (P (-u₀) 0 - P u₀ 0), ?_⟩
        have hd0 : P (-u₀) 0 - P u₀ 0 ≠ 0 := by simp [P]; linarith
        ext i; fin_cases i
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          change p 0 = (p 0 - P u₀ 0) / (P (-u₀) 0 - P u₀ 0) * (P (-u₀) 0 - P u₀ 0) + P u₀ 0
          rw [div_mul_cancel₀ _ hd0]; ring
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          have h1 : (p 0 - P u₀ 0) / (P (-u₀) 0 - P u₀ 0) * (P (-u₀) 1 - P u₀ 1) = p 1 - P u₀ 1 := by
            have hL' : (p 1 - P u₀ 1) * (P (-u₀) 0 - P u₀ 0) - (p 0 - P u₀ 0) * (P (-u₀) 1 - P u₀ 1) = 0 := hLp
            rw [div_mul_eq_mul_div, div_eq_iff hd0]; linarith
          change p 1 = (p 0 - P u₀ 0) / (P (-u₀) 0 - P u₀ 0) * (P (-u₀) 1 - P u₀ 1) + P u₀ 1
          linarith
    let z0 : ℝ² := lam • (z2 - z1) + z1
    have hside_z0 : side z0 = 0 := by
      have hcol_z0 : Collinear ℝ ({a, b, z0} : Set ℝ²) := by
        have hcol_img : Collinear ℝ (φ₀.map '' ({a, b, z0} : Set ℝ²)) := by
          have : φ₀.map '' ({a, b, z0} : Set ℝ²) = {P u₀, P (-u₀), p} := by
            simp only [Set.image_insert_eq, Set.image_singleton, hfa₀, hfb₀]
            have hz0_eq : φ₀.map z0 = p := φ₀.affine_eq z1 z2 lam
            rw [hz0_eq]
          rwa [this]
        exact (φ₀.collinear_iff _).mp hcol_img
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol_z0
      obtain ⟨p0, v, hv⟩ := hcol_z0
      obtain ⟨ra, hra⟩ := hv a (by simp)
      obtain ⟨rb, hrb⟩ := hv b (by simp)
      obtain ⟨rz, hrz⟩ := hv z0 (by simp)
      have eb : b - a = (rb - ra) • v := by rw [hrb, hra]; simp [vadd_eq_add, sub_smul]
      have ez : z0 - a = (rz - ra) • v := by rw [hrz, hra]; simp [vadd_eq_add, sub_smul]
      have hb0 := congrArg (fun x : ℝ² => x 0) eb
      have hb1 := congrArg (fun x : ℝ² => x 1) eb
      have hz0' := congrArg (fun x : ℝ² => x 0) ez
      have hz1' := congrArg (fun x : ℝ² => x 1) ez
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hb0 hb1 hz0' hz1'
      simp only [side, hb0, hb1, hz0', hz1']; ring
    have hside_lin : side z0 = lam * side z2 + (1 - lam) * side z1 := by
      simp only [side, z0, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rcases hside with hp | hn
    · have : 0 < side z0 := by rw [hside_lin]; nlinarith [hp z1 (hTS hz1), hp z2 (hTS hz2)]
      linarith
    · have : side z0 < 0 := by rw [hside_lin]; nlinarith [hn z1 (hTS hz1), hn z2 (hTS hz2)]
      linarith
  have ⟨φ, u, hu, hfa, hfb, hfT, hside_T⟩ : ∃ (φ : Sim2) (u : ℝ), 0 < u ∧
      φ.map a = P u ∧ φ.map b = P (-u) ∧
      (∀ z ∈ T, ∃ t : ℝ, t ≠ 0 ∧ φ.map z = P t) ∧
      (∀ z ∈ T, φ.map z 0 > u ∨ (-u < φ.map z 0 ∧ φ.map z 0 < 0)) := by
    have hpos_iff : ∀ {u t : ℝ}, 0 < u → t ≠ 0 → (0 < t / u - u / t ↔ t > u ∨ (-u < t ∧ t < 0)) := by
      intro u t hu ht
      by_cases htp : 0 < t
      · rw [show t / u - u / t = (t^2 - u^2) / (u * t) by field_simp]
        rw [div_pos_iff_of_pos_right (mul_pos hu htp)]
        constructor
        · intro h; left; nlinarith
        · rintro (h | ⟨_, h⟩); nlinarith; linarith
      · have htn : t < 0 := lt_of_le_of_ne (not_lt.mp htp) ht
        rw [show t / u - u / t = (t^2 - u^2) / (u * t) by field_simp]
        rw [div_pos_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩); nlinarith; right; exact ⟨by nlinarith, htn⟩
        · rintro (h | ⟨hl, hr⟩); linarith; right; exact ⟨by nlinarith, by nlinarith⟩
    rcases hside_const with hpos | hneg
    · refine ⟨φ₀, u₀, hu₀, hfa₀, hfb₀, hfT₀, fun z hz => ?_⟩
      obtain ⟨t, ht0, htz⟩ := hfT₀ z hz
      have hte : φ₀.map z 0 = t := by rw [htz]; simp [P]
      rw [hte]; exact (hpos_iff hu₀ ht0).mp (by rw [← hte]; exact hpos z hz)
    · let φ := swapSim2.comp φ₀
      refine ⟨φ, u₀⁻¹, inv_pos.mpr hu₀, ?_, ?_, ?_, ?_⟩
      · simp [φ, Sim2.comp, swapSim2, hfa₀, P]
      · simp [φ, Sim2.comp, swapSim2, hfb₀, P]
      · intro z hz
        obtain ⟨t, ht0, htz⟩ := hfT₀ z hz
        exact ⟨t⁻¹, inv_ne_zero ht0, by simp [φ, Sim2.comp, swapSim2, htz, P]⟩
      · intro z hz
        obtain ⟨t, ht0, htz⟩ := hfT₀ z hz
        have hte : φ₀.map z 0 = t := by rw [htz]; simp [P]
        have hn := hneg z hz; rw [hte] at hn
        have hpos' : 0 < t⁻¹ / u₀⁻¹ - u₀⁻¹ / t⁻¹ := by
          have : t⁻¹ / u₀⁻¹ - u₀⁻¹ / t⁻¹ = -(t / u₀ - u₀ / t) := by field_simp [hu₀.ne', ht0]; ring
          linarith
        have hfe : φ.map z 0 = t⁻¹ := by simp [φ, Sim2.comp, swapSim2, htz, P]
        rw [hfe]; exact (hpos_iff (inv_pos.mpr hu₀) (inv_ne_zero ht0)).mp hpos'
  -- Enumerate `T` as `Fin 5 → ℝ²`, map to `ts : Fin 5 → ℝ`
  let e := T.equivFinOfCardEq hTc
  let ts : Fin 5 → ℝ := fun i => φ.map (e.symm i).1 0
  have hts_P : ∀ i, φ.map (e.symm i).1 = P (ts i) := by
    intro i
    obtain ⟨t, _, htz⟩ := hfT (e.symm i).1 (e.symm i).2
    have hte : ts i = t := by simp only [ts]; rw [htz]; simp [P]
    rw [hte, htz]
  have hts_inj : Function.Injective ts := by
    intro i j h
    have heq : φ.map (e.symm i).1 = φ.map (e.symm j).1 := by rw [hts_P i, hts_P j, h]
    exact e.symm.injective (Subtype.ext (φ.inj heq))
  have hts_side : ∀ i, ts i > u ∨ (-u < ts i ∧ ts i < 0) :=
    fun i => hside_T (e.symm i).1 (e.symm i).2
  set S7 : Finset ℝ² := {P u, P (-u)} ∪ Finset.univ.image (fun i => P (ts i))
  have hS7_sub : S7 ⊆ X.image φ.map := by
    intro p hp
    simp only [S7, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with (rfl | rfl) | ⟨i, rfl⟩
    · exact Finset.mem_image.mpr ⟨a, haX, hfa⟩
    · exact Finset.mem_image.mpr ⟨b, hbX, hfb⟩
    · exact Finset.mem_image.mpr ⟨(e.symm i).1, hTX (e.symm i).2, hts_P i⟩
  have hS7_gp : InGeneralPosition (S7 : Set ℝ²) := by
    have hgpX := φ.inGeneralPosition hgp
    have hsub_set : (S7 : Set ℝ²) ⊆ φ.map '' (X : Set ℝ²) := by
      intro p hp; simpa [Finset.coe_image] using Finset.coe_subset.mpr hS7_sub hp
    exact ⟨fun _ hx _ hy _ hz => hgpX.1 (hsub_set hx) (hsub_set hy) (hsub_set hz),
           fun s hs => hgpX.2 s (hs.trans hsub_set)⟩
  have hS7_min : ∀ p ∈ S7, ∀ q ∈ S7, p ≠ q → dist (P u) (P (-u)) ≤ dist p q := by
    intro p hp q hq hpq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hS7_sub hp)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hS7_sub hq)
    have hxy : x ≠ y := fun e => hpq (by rw [e])
    rw [← hfa, ← hfb, φ.dist_eq, φ.dist_eq]
    exact mul_le_mul_of_nonneg_left (hmin x hx y hy hxy) φ.scale_pos.le
  -- Partition `Fin 5` by sign of `ts i`
  set posF := Finset.univ.filter (fun i : Fin 5 => 0 < ts i)
  set negF := Finset.univ.filter (fun i : Fin 5 => ts i < 0)
  have hsum5 : posF.card + negF.card = 5 := by
    have hdisj : Disjoint posF negF := Finset.disjoint_filter.mpr (fun i _ h1 h2 => by linarith)
    have hunion : posF ∪ negF = Finset.univ := by
      ext i; simp only [posF, negF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [iff_true]
      rcases hts_side i with h | ⟨_, h⟩
      · exact Or.inl (hu.trans h)
      · exact Or.inr h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hpull : ∀ Y ⊆ S7, Y.card = 5 → HasDistinctCircumradii Y →
      ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z :=
    fun Y hY hYc hYr => φ.pull_rainbow (hY.trans hS7_sub) hYc hYr
  have hsame_from : ∀ (u' : ℝ) (ts' : Fin 5 → ℝ),
      let S7' : Finset ℝ² := {P u', P (-u')} ∪ Finset.univ.image (fun i => P (ts' i))
      0 < u' →
      Function.Injective ts' →
      (∀ i, ts' i > u' ∨ (-u' < ts' i ∧ ts' i < 0)) →
      (∀ p ∈ S7', ∀ q ∈ S7', p ≠ q → dist (P u') (P (-u')) ≤ dist p q) →
      (Finset.univ.filter (fun i => 0 < ts' i)).card = 5 →
      ∃ Y ⊆ S7', Y.card = 5 ∧ HasDistinctCircumradii Y := by
    intro u' ts' S7' hu' hts_inj' hts_side' hS7_min' h5'
    have hpos_all : ∀ i, u' < ts' i := fun i => by
      have : i ∈ Finset.univ.filter (fun i : Fin 5 => 0 < ts' i) := by
        rw [Finset.eq_univ_of_card (Finset.univ.filter (fun i : Fin 5 => 0 < ts' i)) (by rw [h5']; simp)]; simp
      have hp := (Finset.mem_filter.mp this).2
      rcases hts_side' i with h | ⟨_, h⟩; exact h; linarith
    let sorted := (Finset.univ.image ts').sort (· ≤ ·)
    have hlen : sorted.length = 5 := by
      rw [Finset.length_sort, Finset.card_image_of_injective _ hts_inj', Finset.card_fin]
    let t : Nat → ℝ := fun i => if i = 0 then u' else sorted.getD (i - 1) 0
    have ht_pos : ∀ i ≤ 5, 0 < t i := by
      intro i hi
      by_cases h0' : i = 0
      · simp [t, h0', hu']
      · simp only [t, h0', ↓reduceIte]
        have hm : sorted[i - 1]'(by omega) ∈ Finset.univ.image ts' := by
          rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
        rw [List.getD_eq_getElem _ _ (by omega)]
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
        rw [← hj]; exact hu'.trans (hpos_all j)
    have ht_inc : ∀ i j, i < j → j ≤ 5 → t i < t j := by
      intro i j hij hj
      by_cases h0' : i = 0
      · have hj0 : j ≠ 0 := by omega
        simp only [t, h0', hj0, ↓reduceIte]
        have hm : sorted[j - 1]'(by omega) ∈ Finset.univ.image ts' := by
          rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
        rw [List.getD_eq_getElem _ _ (by omega)]
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
        rw [← hk]; exact hpos_all k
      · have hj0 : j ≠ 0 := by omega
        simp only [t, h0', hj0, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have hsorted := Finset.pairwise_sort (Finset.univ.image ts') (· ≤ ·)
        have hle := List.pairwise_iff_getElem.mp hsorted (i - 1) (j - 1) (by rw [hlen]; omega) (by rw [hlen]; omega) (by omega)
        have hnd := (Finset.univ.image ts').sort_nodup (· ≤ ·)
        have hne : sorted[i - 1]'(by omega) ≠ sorted[j - 1]'(by omega) :=
          fun he => by
            have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i - 1, by rw [hlen]; omega⟩) (a₂ := ⟨j - 1, by rw [hlen]; omega⟩) he
            simp only [Fin.mk.injEq] at this; omega
        exact lt_of_le_of_ne hle hne
    have hsub6 : (Finset.range 6).image (fun i => P (t i)) ⊆ S7' := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hi5 : i ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h0' : i = 0
      · simp [t, h0', S7']
      · simp only [t, h0', ↓reduceIte, S7', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        right
        have hm : sorted[i - 1]'(by omega) ∈ Finset.univ.image ts' := by
          rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
        rw [List.getD_eq_getElem _ _ (by omega)]
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
        exact ⟨a, by rw [ha]⟩
    have hmem_range : ∀ i ≤ 5, P (t i) ∈ S7' := fun i hi =>
      hsub6 (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    have hd1 : dist (P (t 0)) (P (-t 0)) ≤ dist (P (t 1)) (P (t 0)) :=
      hS7_min' _ (hmem_range 1 (by omega)) _ (hmem_range 0 (by omega))
        (fun e => (ht_inc 0 1 (by omega) (by omega)).ne' (P_inj e))
    have hd2 : dist (P (t 0)) (P (-t 0)) ≤ dist (P (t 2)) (P (t 1)) :=
      hS7_min' _ (hmem_range 2 (by omega)) _ (hmem_range 1 (by omega))
        (fun e => (ht_inc 1 2 (by omega) (by omega)).ne' (P_inj e))
    obtain ⟨Y, hY, hYc, hYr⟩ := same_branch_geom t ht_pos ht_inc hd1 hd2
    exact ⟨Y, hY.trans hsub6, hYc, hYr⟩
  -- Symmetry `ψ(x, y) = (-y, -x)` sends `P(t) ↦ P(-t⁻¹)`, swapping the two branches.
  let ψ : Sim2 := swapSim2.comp negSim2
  let u' : ℝ := u⁻¹
  let ts' : Fin 5 → ℝ := fun i => -(ts i)⁻¹
  have hψ_P : ∀ t : ℝ, ψ.map (P t) = P (-t⁻¹) := by
    intro t; ext i; fin_cases i
    · change -t⁻¹ = -t⁻¹; rfl
    · change -t = (-t⁻¹)⁻¹; rw [inv_neg, inv_inv]
  have hu' : 0 < u' := inv_pos.mpr hu
  have hts_ne : ∀ i, ts i ≠ 0 := fun i h => by
    rcases hts_side i with h' | ⟨_, h'⟩ <;> linarith
  have hts'_inj : Function.Injective ts' := fun i j h => by
    have : (ts i)⁻¹ = (ts j)⁻¹ := by linarith
    exact hts_inj (inv_injective this)
  have hts'_side : ∀ i, ts' i > u' ∨ (-u' < ts' i ∧ ts' i < 0) := by
    intro i; simp only [ts', u']
    rcases hts_side i with h | ⟨hl, hr⟩
    · right; constructor
      · have := inv_strictAnti₀ hu h; linarith
      · have : 0 < (ts i)⁻¹ := inv_pos.mpr (hu.trans h); linarith
    · left
      have hpos_neg : 0 < -ts i := by linarith
      have := inv_strictAnti₀ hpos_neg (show -ts i < u by linarith)
      rw [inv_neg] at this; linarith
  set S7' : Finset ℝ² := {P u', P (-u')} ∪ Finset.univ.image (fun i => P (ts' i))
  have hS7'_eq : S7' = S7.image ψ.map := by
    have h1 : ({P u', P (-u')} : Finset ℝ²) = ({P u, P (-u)} : Finset ℝ²).image ψ.map := by
      rw [Finset.image_insert, Finset.image_singleton, hψ_P u, hψ_P (-u), inv_neg, neg_neg]
      exact Finset.pair_comm (P u') (P (-u'))
    have h2 : Finset.univ.image (fun i : Fin 5 => P (ts' i)) =
        (Finset.univ.image (fun i : Fin 5 => P (ts i))).image ψ.map := by
      rw [Finset.image_image]
      exact Finset.image_congr fun i _ => (hψ_P (ts i)).symm
    change ({P u', P (-u')} ∪ Finset.univ.image (fun i => P (ts' i))) =
      ({P u, P (-u)} ∪ Finset.univ.image (fun i => P (ts i))).image ψ.map
    rw [Finset.image_union, h1, h2]
  have hS7'_gp : InGeneralPosition (S7' : Set ℝ²) := by
    rw [hS7'_eq, Finset.coe_image]; exact ψ.inGeneralPosition hS7_gp
  have hS7'_min : ∀ p ∈ S7', ∀ q ∈ S7', p ≠ q → dist (P u') (P (-u')) ≤ dist p q := by
    intro p hp q hq hpq
    rw [hS7'_eq] at hp hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    have hxy : x ≠ y := fun e => hpq (by rw [e])
    have h1 : P u' = ψ.map (P (-u)) := by rw [hψ_P, inv_neg, neg_neg]
    have h2 : P (-u') = ψ.map (P u) := by rw [hψ_P]
    rw [h1, h2, ψ.dist_eq, ψ.dist_eq, dist_comm (P (-u)) (P u)]
    exact mul_le_mul_of_nonneg_left (hS7_min x hx y hy hxy) ψ.scale_pos.le
  have hpull' : ∀ Y ⊆ S7', Y.card = 5 → HasDistinctCircumradii Y →
      ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z := fun Y hY hYc hYr => by
    rw [hS7'_eq] at hY
    obtain ⟨Y0, hY0, hY0c, hY0r⟩ := ψ.pull_rainbow hY hYc hYr
    exact hpull Y0 hY0 hY0c hY0r
  have hpos'_eq : (Finset.univ.filter (fun i : Fin 5 => 0 < ts' i)) = negF := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ts', negF]
    constructor
    · intro h; by_contra hc; push Not at hc
      have : 0 < ts i := lt_of_le_of_ne hc (hts_ne i).symm
      have : 0 < (ts i)⁻¹ := inv_pos.mpr this; linarith
    · intro h
      have : (ts i)⁻¹ < 0 := inv_lt_zero.mpr h; linarith
  have hneg'_eq : (Finset.univ.filter (fun i : Fin 5 => ts' i < 0)) = posF := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ts', posF]
    constructor
    · intro h; by_contra hc; push Not at hc
      have : ts i < 0 := lt_of_le_of_ne hc (hts_ne i)
      have : (ts i)⁻¹ < 0 := inv_lt_zero.mpr this; linarith
    · intro h
      have : 0 < (ts i)⁻¹ := inv_pos.mpr h; linarith
  have hpos_neg : ∀ (n : ℕ), posF.card = n → (n = 5 ∨ n = 4 ∨ n = 3 ∨ n = 2 ∨ n = 1 ∨ n = 0) := by omega
  rcases hpos_neg posF.card rfl with h5 | h4 | h3 | h2 | h1 | h0
  · obtain ⟨Y, hY, hYc, hYr⟩ := hsame_from u ts hu hts_inj hts_side hS7_min h5
    exact hpull Y hY hYc hYr
  · obtain ⟨Y, hY, hYc, hYr⟩ := h41 u ts hu hts_inj hts_side hS7_gp hS7_min h4 (show negF.card = 1 by omega)
    exact hpull Y hY hYc hYr
  · obtain ⟨Y, hY, hYc, hYr⟩ := h32 u ts hu hts_inj hts_side hS7_gp hS7_min h3 (show negF.card = 2 by omega)
    exact hpull Y hY hYc hYr
  · obtain ⟨Y, hY, hYc, hYr⟩ := h32 u' ts' hu' hts'_inj hts'_side hS7'_gp hS7'_min
      (by rw [hpos'_eq]; omega) (by rw [hneg'_eq]; exact h2)
    exact hpull' Y hY hYc hYr
  · obtain ⟨Y, hY, hYc, hYr⟩ := h41 u' ts' hu' hts'_inj hts'_side hS7'_gp hS7'_min
      (by rw [hpos'_eq]; omega) (by rw [hneg'_eq]; exact h1)
    exact hpull' Y hY hYc hYr
  · obtain ⟨Y, hY, hYc, hYr⟩ := hsame_from u' ts' hu' hts'_inj hts'_side hS7'_min
      (by rw [hpos'_eq]; omega)
    exact hpull' Y hY hYc hYr

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R4_H1_R1
