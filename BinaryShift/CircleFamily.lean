module

public import BinaryShift.CircleTuple
public import BinaryShift.CircleDense

@[expose] public section


/-!
The stationary product in §2.2, with a prescribed first process and
independent Haar-distributed circle intercepts in every other block.
The choice of auxiliary angles is made once in each rank.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set

def circleAngles (r : ℕ) : Fin (r+2) → Phase :=
  (exists_dense_angles (restGaps (auxWeight r)) aux_gap).choose

theorem circleAngles_dense (r : ℕ) :
    DenseRange (fun k : ℤ =>
      (rotor ^ k, fun i => k • (restGaps (auxWeight r) i • circleAngles r i))) :=
  (exists_dense_angles (restGaps (auxWeight r)) aux_gap).choose_spec

theorem circleAngles_forward (r : ℕ) (i : Fin (r+2)) :
    DenseRange (fun k : ℕ => k • circleAngles r i) :=
  dense_single_angle (circleAngles_dense r) i

theorem circleAngles_ergodic (r : ℕ) :
    Ergodic (phaseAct (restGaps (auxWeight r)) (circleAngles r)) (phaseLaw (r+2)) :=
  dense_rotation_ergodic (circleAngles_dense r)

def circleFamily (r : ℕ) (η : Measure Bits) : Blocks r → Measure Bits :=
  circleTuple (circleAngles r) η

variable {r : ℕ} {η : Measure Bits}

@[simp] theorem circleFamily_zero (r : ℕ) (η : Measure Bits) : circleFamily r η 0 = η :=
  circleTuple_zero _ _

@[simp] theorem circleFamily_succ (j : Fin (r+2)) :
    circleFamily r η j.succ = circleLaw (circleAngles r j) :=
  circleTuple_succ _ _ _

instance circleFamily_probability [IsProbabilityMeasure η] (i : Blocks r) :
    IsProbabilityMeasure (circleFamily r η i) := circleTuple_probability _ _ _

theorem circleFamily_stationary (h : MeasurePreserving (shift 1) η η) (i : Blocks r) :
    MeasurePreserving (shift 1) (circleFamily r η i) (circleFamily r η i) :=
  circleTuple_stationary _ h i

theorem circleFamily_atomless (h : AtomlessFuture η) (i : Blocks r) :
    AtomlessFuture (circleFamily r η i) :=
  circleTuple_atomless (circleAngles_forward r) h i

theorem circleFamily_rest (r : ℕ) (η : Measure Bits) :
    Ergodic (restAct (auxWeight r)) (restLaw rotationLaw (circleFamily r η)) :=
  circleTuple_rest (circleAngles r) η (auxWeight r) (aux_second r) (circleAngles_ergodic r)

variable [IsProbabilityMeasure η]

theorem circle_readShift (r : ℕ) :
    MeasurePreserving readShift (carrierLaw rotationLaw (circleFamily r η)) η := by
  simpa only [circleFamily_zero] using measurePreserving_readShift rotationLaw (circleFamily r η)

theorem circle_invariant (ht : MeasurePreserving (shift 1) η η) (a : Parameters r) :
    MeasurePreserving (onCarrier (weights a)) (carrierLaw rotationLaw (circleFamily r η))
      (carrierLaw rotationLaw (circleFamily r η)) :=
  measurePreserving_onCarrier rotationLaw _ (circleFamily_stationary ht) _

/-- Joint ergodicity for the independent circle construction. -/
theorem circle_carrier_ergodic (ht : Ergodic (shift 1) η)
    {A : Set (carrierSet (r+3))} (ha : MeasurableSet A)
    (hi : ∀ a : Parameters r, (onCarrier (weights a)) ⁻¹' A = A) :
    carrierLaw rotationLaw (circleFamily r η) A = 0 ∨
    carrierLaw rotationLaw (circleFamily r η) Aᶜ = 0 :=
  carrier_ergodic_of_rest _ (circleFamily_stationary ht.toMeasurePreserving)
    (by simpa only [circleFamily_zero] using ht) (circleFamily_rest r η) ha hi

end BinaryShift
