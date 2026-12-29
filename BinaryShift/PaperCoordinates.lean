module

public import BinaryShift.Conclusion

@[expose] public section


/-!
Coordinate checks for §§2.1–2.4. The paper's rank is r + 2 and its number
of planes is r + 3. Lean numbers the planes starting at 0. Within each
plane false is the first coordinate and true is the second.
-/

noncomputable section
namespace BinaryShift
open Cycle

/-- The parameter (m,n) in rank two. -/
def rankTwoParameters (m n : ℤ) : Parameters 0 := Multiplicative.ofAdd ![m,n]

/-- The three plane weights from §2.1, including the final compensating row. -/
theorem rankTwo_weights (m n : ℤ) :
    weights (rankTwoParameters m n) = ![m+n,n,-m-2*n] := by
  funext i
  fin_cases i
  · exact weight_first _
  · exact weight_second _
  · change weights _ (Fin.last 2) = -m-2*n
    rw [weights, Fin.snoc_last, Fin.sum_univ_two]
    simp [rows, rankTwoParameters]
    ring

/-- All three signed cyclic gaps, with the last edge returning to plane 1. -/
theorem rankTwo_gaps (m n : ℤ) :
    (fun i => weights (rankTwoParameters m n) i - weights (rankTwoParameters m n) (i+1)) =
      ![m,m+3*n,-2*m-3*n] := by
  rw [rankTwo_weights]
  funext i
  fin_cases i
  · change m + n - n = m
    ring
  · change n - (-m - 2*n) = m + 3*n
    ring
  · change -m - 2*n - (m+n) = -2*m - 3*n
    ring

variable {r : ℕ}

/-- The diagonal element d(n) k(4^n₂) of §2.1. -/
theorem acting_formula (a : Parameters r) :
    acting r a = dilate three (weights a) (weights_zero a) *
      twist (unitAtThree (rotor ^ (a.toAdd 1))) := by
  rw [← weight_second a]
  rfl

/-- Both series in §2.2, with j = -n-1 in the finite-place sum. -/
theorem code_series (e : Bits) :
    code e =
      (∑' n : ℕ, (digit e n : ℝ) * (1 / 3 : ℝ) ^ (n + 1),
       -(∑' n : ℕ, (3 : ℚ_[3]) ^ n * digit e (-(n : ℤ) - 1))) := rfl

/-- Equation (3) on the quotient for every parameter and every coded point. -/
theorem cyclic_action (a : Parameters r) (p : Model (r+3)) :
    acting r a • phi p = phi (rotor ^ (a.toAdd 1) * p.1,
      fun i => shift (weights a i - weights a (i+1)) (p.2 i)) := by
  rw [← weight_second a]
  exact equivariant (weights a) (weights_zero a) p

/-- The same identity written in the coordinates of the embedded compact set. -/
theorem cyclic_translate (a : Parameters r) (p : Model (r+3)) :
    translate a (parametrization p) = parametrization (rotor ^ (a.toAdd 1) * p.1,
      fun i => shift (weights a i - weights a (i+1)) (p.2 i)) := by
  apply Subtype.ext
  rw [translate_val, parametrization_apply, parametrization_apply, cyclic_action]

/-- Both rows of the first real block have the same entry in column 3.
They are off the identity diagonal because there are at least three planes. -/
theorem representative_real_entry (p : Model (r+3)) (b : Bool) :
    realMap (representative p) (0,b) (1,false) = future (p.2 0) := by
  have hn : (0 : Blocks r) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  rw [real_representative]
  change U _ (0,b) (1,false) = _
  simp [U_apply, hn]

/-- The paper's real entry (1,3). -/
theorem representative_entry_13 (p : Model (r+3)) :
    (representative p (0,false) (1,false)).1 = future (p.2 0) :=
  representative_real_entry p false

/-- The real entry (2,3) used for countable projections in Average.lean. -/
theorem representative_entry_23 (p : Model (r+3)) :
    (representative p (0,true) (0+1,false)).1 = future (p.2 0) := by
  rw [zero_add]
  exact representative_real_entry p true


/-- The compensating integer B_* = (s−2)(s−1)/2 with s = r+3. -/
def cycleB (r : ℕ) : ℤ := ((r+1) * (r+2) / 2 : ℕ)

private theorem cycleB_sum (r : ℕ) : ∑ i : Fin (r+2), (i.val : ℤ) = cycleB r := by
  have he : ∑ i : Fin (r+2), i.val = (r+1) * (r+2) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => n), Finset.sum_range_id]
    rw [Nat.mul_comm]
    rfl
  unfold cycleB
  exact_mod_cast he

/-- The first weight column has entries 1,0,2,3,… before the final plane. -/
theorem first_column (r : ℕ) :
    (∀ i : Fin (r+2), weights (firstGenerator r) i.castSucc =
      if i = 0 then 1 else if i = 1 then 0 else (i.val : ℤ)) ∧
    weights (firstGenerator r) (Fin.last (r+2)) = -cycleB r := by
  have h (i : Fin (r+2)) : rows (firstGenerator r) i =
      (i.val : ℤ) + (if i = 0 then 1 else 0) - (if i = 1 then 1 else 0) := by
    by_cases h0 : i = 0
    · subst i; simp [firstGenerator, rows]
    by_cases h1 : i = 1
    · subst i; simp [firstGenerator, rows]
    simp [firstGenerator, rows, h0, h1]
  constructor
  · intro i
    rw [weight_cast, h]
    by_cases h0 : i = 0
    · subst i; simp
    by_cases h1 : i = 1
    · subst i; simp
    simp [h0,h1]
  · simp only [weights, Fin.snoc_last, h, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, cycleB_sum]
    simp

/-- The second weight column has entries 1,1,2,3,… before the final plane. -/
theorem second_column (r : ℕ) :
    (∀ i : Fin (r+2), weights (secondGenerator r) i.castSucc =
      if i = 0 then 1 else (i.val : ℤ)) ∧
    weights (secondGenerator r) (Fin.last (r+2)) = -cycleB r - 1 := by
  have h (i : Fin (r+2)) : rows (secondGenerator r) i =
      (i.val : ℤ) + (if i = 0 then 1 else 0) := by
    by_cases h0 : i = 0
    · subst i; simp [secondGenerator, rows]
    by_cases h1 : i = 1
    · subst i; simp [secondGenerator, rows]
    simp [secondGenerator, rows, h0, h1]
  constructor
  · intro i
    rw [weight_cast, h]
    split_ifs with h0
    · subst i; simp
    · simp
  · simp only [weights, Fin.snoc_last, h, Finset.sum_add_distrib, cycleB_sum]
    simp
    ring

/-- Each remaining column is the difference of two coordinate vectors. -/
theorem remaining_column (j : Fin (r+2)) (hj : 2 ≤ j.val) :
    let a : Parameters r := Multiplicative.ofAdd (Pi.single j 1)
    (∀ i : Fin (r+2), weights a i.castSucc = if i = j then 1 else 0) ∧
    weights a (Fin.last (r+2)) = -1 := by
  intro a
  have hj0 : (0 : Fin (r+2)) ≠ j := Fin.ne_of_val_ne (by simp; omega)
  have hj1 : (1 : Fin (r+2)) ≠ j := Fin.ne_of_val_ne (by simp; omega)
  have h (i : Fin (r+2)) : rows a i = if i = j then 1 else 0 := by
    by_cases hi : i = j
    · subst i; simp [rows, a, hj0, hj1, hj0.symm, hj1.symm]
    simp [rows, a, hi, hj0, hj1]
  exact ⟨fun i => (weight_cast _ _).trans (h i), by simp [weights, h]⟩

end BinaryShift
