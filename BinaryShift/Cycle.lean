module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section


/-!
# The cyclic matrix construction of Section 2

The column indexed by `false` is the positive one in each two-dimensional plane.
Factor the nilpotent part of the unipotent as `P * Q z`. The cancellation `Q z * P = 0`
both proves the additive law and reduces the determinant to the identity matrix by
the Weinstein–Aronszajn identity. This argument works over every commutative ring.
-/

namespace BinaryShift.Cycle
open Matrix

abbrev Idx (s : ℕ) := Fin s × Bool

variable {s : ℕ} [NeZero s] {R : Type*} [CommRing R]

/-- The two equal rows of each block. -/
def P : Matrix (Idx s) (Fin s) R :=
  Matrix.of fun i j => if i.1 = j then 1 else 0

/-- The signed row supported in the next plane, with wraparound. -/
def Q (z : Fin s → R) : Matrix (Fin s) (Idx s) R :=
  Matrix.of fun i j => if i + 1 = j.1 then (if j.2 then -z i else z i) else 0

theorem Q_mul_P (z : Fin s → R) : Q z * P (s := s) (R := R) = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [Fintype.sum_bool, Q, P, Matrix.of_apply, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp

theorem Q_add (x y : Fin s → R) : Q (x + y) = Q x + Q y := by
  ext i j
  simp only [Q, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp [add_comm]

/-- Every pair of nilpotent parts has zero product. -/
theorem nil_mul_nil (x y : Fin s → R) :
    (P (s := s) (R := R) * Q x) * (P (s := s) (R := R) * Q y) = 0 := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc P, Q_mul_P, Matrix.mul_zero, Matrix.zero_mul]

def U (z : Fin s → R) : Matrix (Idx s) (Idx s) R := 1 + P * Q z

theorem U_apply (z : Fin s → R) (i j : Idx s) :
    U z i j = (if i = j then 1 else 0) +
      (if i.1 + 1 = j.1 then (if j.2 then -z i.1 else z i.1) else 0) := by
  rw [U, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    Finset.sum_eq_single i.1]
  · simp [P, Q]
  · intro k _ h
    simp [P, h.symm]
  · simp

@[simp] theorem U_entry (z : Fin s → R) (i : Fin s) :
    U z (i, true) (i + 1, false) = z i := by
  simp [U_apply]

theorem U_injective : Function.Injective (U (s := s) (R := R)) := by
  intro x y h
  funext i
  rw [← U_entry x i, ← U_entry y i, h]

@[simp] theorem det_U (z : Fin s → R) : (U z).det = 1 := by
  rw [U, Matrix.det_one_add_mul_comm, Q_mul_P, add_zero, Matrix.det_one]

@[simp] theorem U_zero : U (0 : Fin s → R) = 1 := by
  ext i j
  simp [U_apply, Matrix.one_apply]

theorem U_add (x y : Fin s → R) : U (x + y) = U x * U y := by
  unfold U
  rw [Q_add, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, nil_mul_nil, add_zero, add_assoc, add_comm (P * Q y)]

/-- The actual element of the special linear group. -/
def unipotent (z : Fin s → R) : Matrix.SpecialLinearGroup (Idx s) R :=
  ⟨U z, det_U z⟩

@[simp] theorem unipotent_val (z : Fin s → R) : (unipotent z).val = U z := rfl

theorem unipotent_add (x y : Fin s → R) :
    unipotent (x + y) = unipotent x * unipotent y :=
  Subtype.ext (U_add x y)

@[simp] theorem unipotent_zero : unipotent (0 : Fin s → R) = 1 := Subtype.ext U_zero

@[simp] theorem unipotent_inv (x : Fin s → R) : (unipotent x)⁻¹ = unipotent (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← unipotent_add, add_neg_cancel, unipotent_zero]

theorem unipotent_injective : Function.Injective (unipotent (s := s) (R := R)) :=
  fun _ _ h => U_injective (congrArg Subtype.val h)

@[fun_prop] theorem continuous_U [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (U (s := s) (R := R)) := by
  apply continuous_matrix
  intro i j
  simp only [U_apply]
  split_ifs <;> fun_prop

@[fun_prop] theorem continuous_unipotent [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (unipotent (s := s) (R := R)) :=
  continuous_U.subtype_mk _

section Diagonal

/-- Scalar action on each plane. -/
def D (b : Rˣ) (w : Fin s → ℤ) : Matrix (Idx s) (Idx s) R :=
  diagonal fun i => (↑(b ^ w i.1) : R)

theorem D_mul_U (b : Rˣ) (w : Fin s → ℤ) (z : Fin s → R) :
    D b w * U z = U (fun i => (↑(b ^ (w i - w (i + 1))) : R) * z i) * D b w := by
  ext i j
  rw [D, Matrix.diagonal_mul, Matrix.mul_diagonal, U_apply, U_apply, mul_add, add_mul]
  congr 1
  · by_cases h : i = j <;> simp [h]
  · by_cases h : i.1 + 1 = j.1
    · have he : (↑(b ^ (w i.1 - w (i.1 + 1))) : R) * z i.1 * (↑(b ^ w (i.1 + 1)) : R) =
          ↑(b ^ w i.1) * z i.1 := by
        rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, sub_add_cancel]
      simp only [← h]
      split <;> simp [he]
    · simp [h]

omit [NeZero s] in
theorem D_add (b : Rˣ) (v w : Fin s → ℤ) :
    D b (v + w) = D b v * D b w := by
  simp [D, Matrix.diagonal_mul_diagonal, _root_.zpow_add]

omit [NeZero s] in
theorem det_D (b : Rˣ) (w : Fin s → ℤ) (hw : ∑ i, w i = 0) : (D b w).det = 1 := by
  have p (t : Finset (Fin s)) : (∏ i ∈ t, (↑(b ^ w i) : R)) = ↑(b ^ (∑ i ∈ t, w i)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, _root_.zpow_add, Units.val_mul]
  rw [D, Matrix.det_diagonal, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, Finset.prod_mul_distrib, p, hw, zpow_zero, Units.val_one, one_mul]

/-- The split diagonal, with the zero-sum condition on its weights. -/
def dilate (b : Rˣ) (w : Fin s → ℤ) (hw : ∑ i, w i = 0) :
    Matrix.SpecialLinearGroup (Idx s) R := ⟨D b w, det_D b w hw⟩

theorem dilate_mul_unipotent (b : Rˣ) (w : Fin s → ℤ) (hw : ∑ i, w i = 0)
    (z : Fin s → R) :
    dilate b w hw * unipotent z =
    unipotent (fun i => (↑(b ^ (w i - w (i + 1))) : R) * z i) * dilate b w hw :=
  Subtype.ext (D_mul_U b w z)

end Diagonal

section Twist

/-- The two scalar entries on plane `i` are reciprocal powers with exponent `i.val+1`. -/
def twistEntry (u : Rˣ) (i : Idx s) : R :=
  if i.2 then (↑(u⁻¹) : R) ^ (i.1.val + 1) else (↑u : R) ^ (i.1.val + 1)

omit [NeZero s] in
theorem det_twist (u : Rˣ) : (diagonal (twistEntry (s := s) u)).det = 1 := by
  rw [Matrix.det_diagonal, Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro i _
  simp only [Fintype.prod_bool, twistEntry, ite_true, Bool.false_eq_true, ite_false,
    ← mul_pow, Units.inv_mul, one_pow]

def twist (u : Rˣ) : Matrix.SpecialLinearGroup (Idx s) R :=
  ⟨diagonal (twistEntry u), det_twist u⟩

omit [NeZero s] in
theorem twist_apply (u : Rˣ) (i j : Idx s) :
    twist u i j = if i = j then
      (if i.2 then (↑(u⁻¹) : R) ^ (i.1.val + 1) else (↑u : R) ^ (i.1.val + 1))
      else 0 := by
  change diagonal (twistEntry u) i j = _
  rw [Matrix.diagonal_apply, twistEntry]

@[simp] theorem twist_first (u : Rˣ) :
    twist (s := s) u (0, false) (0, false) = (u : R) := by
  simp [twist_apply]

theorem twist_injective : Function.Injective (twist (s := s) (R := R)) := by
  intro u v h
  apply Units.ext
  rw [← twist_first (s := s) u, ← twist_first (s := s) v, h]

omit [NeZero s] in
@[simp] theorem twist_one : twist (s := s) (1 : Rˣ) = 1 := by
  apply Subtype.ext
  change diagonal (twistEntry (s := s) (1 : Rˣ)) = 1
  ext i j
  simp [Matrix.diagonal_apply, twistEntry, Matrix.one_apply]

omit [NeZero s] in
theorem twist_mul (u v : Rˣ) : twist (s := s) (u * v) = twist u * twist v := by
  apply Subtype.ext
  change diagonal (twistEntry (s := s) (u * v)) = diagonal (twistEntry u) * diagonal (twistEntry v)
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [twistEntry, mul_inv, Units.val_mul, mul_pow]
  split <;> rfl

omit [NeZero s] in
@[simp] theorem twist_inv (u : Rˣ) : (twist (s := s) u)⁻¹ = twist u⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← twist_mul, mul_inv_cancel, twist_one]

omit [NeZero s] in
theorem D_mul_twist (b : Rˣ) (w : Fin s → ℤ) (u : Rˣ) :
    D b w * (twist u).val = (twist u).val * D b w :=
  Matrix.commute_diagonal _ _ |>.eq

omit [NeZero s] in
theorem dilate_mul_twist (b : Rˣ) (w : Fin s → ℤ)
    (hw : ∑ i, w i = 0) (u : Rˣ) :
    dilate b w hw * twist u = twist u * dilate b w hw :=
  Subtype.ext (D_mul_twist b w u)

omit [NeZero s] in
@[fun_prop] theorem continuous_twist [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (twist (s := s) (R := R)) := by
  apply Continuous.subtype_mk
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  simp only [twistEntry]
  split <;> fun_prop

end Twist

end BinaryShift.Cycle
