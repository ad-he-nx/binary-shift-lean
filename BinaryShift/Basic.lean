module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Order

@[expose] public section


/-! The two-sided binary shift with the product topology. -/
namespace BinaryShift

abbrev Bits := ℤ → Bool

def digit (e : Bits) (i : ℤ) : ℕ := if e i then 1 else 0

def shift (n : ℤ) (e : Bits) : Bits := fun i => e (i + n)

@[simp] theorem shift_apply (n : ℤ) (e : Bits) (i : ℤ) :
    shift n e i = e (i + n) := rfl

@[simp] theorem shift_zero (e : Bits) : shift 0 e = e := by
  ext i
  simp

theorem shift_add (m n : ℤ) (e : Bits) : shift (m + n) e = shift m (shift n e) := by
  ext i
  simp [add_assoc]

@[simp] theorem shift_cancel (m : ℤ) (e : Bits) : shift m (shift (-m) e) = e := by
  rw [← shift_add, add_neg_cancel, shift_zero]

@[fun_prop] theorem continuous_shift (n : ℤ) : Continuous (shift n) :=
  continuous_pi fun i => continuous_apply (i + n)

end BinaryShift
