module

public import BinaryShift.Model

@[expose] public section


/-!
# The two projections of the arithmetic group

The finite-place inclusion has identity real projection. It is not induced by
a unital ring map, so both the determinant and the multiplication law are
checked using the two projections separately.
-/
noncomputable section
namespace BinaryShift

open Cycle Matrix
variable {s : ℕ}

abbrev LocalSL (s : ℕ) := SpecialLinearGroup (Idx s) ℚ_[3]

def finiteMap : Ambient (Idx s) →* LocalSL s :=
  SpecialLinearGroup.map (RingHom.snd _ _)

theorem finiteMap_apply (g : Ambient (Idx s)) (i j : Idx s) : finiteMap g i j = (g i j).2 := rfl

theorem two_place_ext {g h : Ambient (Idx s)} (h₁ : realMap g = realMap h)
    (h₂ : finiteMap g = finiteMap h) : g = h := by
  apply SpecialLinearGroup.ext
  intro i j
  exact Prod.ext (congrArg (fun m => m.val i j) h₁) (congrArg (fun m => m.val i j) h₂)

def pairMatrix (f : SpecialLinearGroup (Idx s) ℝ) (g : LocalSL s) :
    Matrix (Idx s) (Idx s) Places :=
  Matrix.of fun i j => (f i j, g i j)

theorem det_pairMatrix (f : SpecialLinearGroup (Idx s) ℝ) (g : LocalSL s) :
    (pairMatrix f g).det = 1 := by
  apply Prod.ext
  · change (RingHom.fst ℝ ℚ_[3]) (pairMatrix f g).det = 1
    rw [RingHom.map_det]
    exact f.property
  · change (RingHom.snd ℝ ℚ_[3]) (pairMatrix f g).det = 1
    rw [RingHom.map_det]
    exact g.property

/-- Split the special linear group over the product ring into its factors. -/
def splitPlaces : Ambient (Idx s) ≃* (SpecialLinearGroup (Idx s) ℝ × LocalSL s) where
  toFun g := (realMap g, finiteMap g)
  invFun x := ⟨pairMatrix x.1 x.2, det_pairMatrix x.1 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := Prod.ext (map_mul realMap a b) (map_mul finiteMap a b)

/-- Inclusion of the finite-place group with trivial real component. -/
def finiteLift : LocalSL s →* Ambient (Idx s) where
  toFun g := splitPlaces.symm (1, g)
  map_one' := splitPlaces.symm.map_one
  map_mul' x y := by simpa using splitPlaces.symm.map_mul (1, x) (1, y)

@[simp] theorem realMap_finiteLift (g : LocalSL s) : realMap (finiteLift g) = 1 := rfl

@[simp] theorem finiteMap_finiteLift (g : LocalSL s) : finiteMap (finiteLift g) = g := rfl

theorem finiteLift_injective : Function.Injective (finiteLift (s := s)) :=
  Function.LeftInverse.injective (fun g => finiteMap_finiteLift g)

theorem finiteLift_range : (finiteLift (s := s)).range = realMap.ker := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact realMap_finiteLift x
  · intro hg
    exact ⟨finiteMap g, two_place_ext ((realMap_finiteLift _).trans
      (MonoidHom.mem_ker.mp hg).symm) (finiteMap_finiteLift _)⟩

@[fun_prop] theorem continuous_finiteLift : Continuous (finiteLift (s := s)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact continuous_const.prodMk
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal))

theorem conjugate_finiteLift (a : Ambient (Idx s)) (g : LocalSL s) :
    a * finiteLift g * a⁻¹ = finiteLift (finiteMap a * g * (finiteMap a)⁻¹) := by
  apply two_place_ext <;> simp

end BinaryShift
