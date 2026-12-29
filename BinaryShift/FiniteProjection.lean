module

public import BinaryShift.Local

@[expose] public section


/-! Projection formulas for the cyclic model at the finite place. -/

noncomputable section
namespace BinaryShift

open Cycle Matrix
variable {s : ℕ}

def finiteUnit : rotations →* ℚ_[3]ˣ :=
  (Units.map (RingHom.snd ℝ ℚ_[3]).toMonoidHom).comp unitAtThree

theorem finiteUnit_injective : Function.Injective finiteUnit := by
  intro u v h
  exact Subtype.ext (Units.ext (Subtype.ext (congrArg (fun w : ℚ_[3]ˣ => w.val) h)))

theorem finite_twist (u : rotations) :
    finiteMap (s := s) (twist (unitAtThree u)) = twist (finiteUnit u) := by
  apply SpecialLinearGroup.ext
  intro i j
  rw [finiteMap_apply, twist_apply, twist_apply]
  split_ifs
  · rw [show ∀ (x : Places) (n : ℕ), (x ^ n).2 = x.2 ^ n from map_pow (RingHom.snd ℝ ℚ_[3])]
    rfl
  · rw [show ∀ (x : Places) (n : ℕ), (x ^ n).2 = x.2 ^ n from map_pow (RingHom.snd ℝ ℚ_[3])]
    rfl
  · rfl

@[fun_prop] theorem continuous_finiteMap : Continuous (finiteMap (s := s)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact (continuous_entry i j).snd

variable [NeZero s]

theorem finite_unipotent (x : Fin s → Places) :
    finiteMap (unipotent x) = unipotent (fun i => (x i).2) := by
  apply SpecialLinearGroup.ext
  intro i j
  rw [finiteMap_apply]
  change (U x i j).2 = U _ i j
  rw [U_apply, U_apply]
  split_ifs <;> rfl

theorem finite_representative (p : Model s) :
    finiteMap (representative p) =
      twist (finiteUnit p.1) * unipotent (fun i => past (p.2 i)) := by
  rw [representative, map_mul, finite_twist, finite_unipotent]
  rfl

end BinaryShift
