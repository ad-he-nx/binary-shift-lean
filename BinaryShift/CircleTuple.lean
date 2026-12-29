module

public import BinaryShift.CircleCode
public import BinaryShift.Generators

@[expose] public section


/-! Independent circle codes for all residual coordinates. The first coordinate
is kept free, so every law in the construction uses the same auxiliary angles. -/

noncomputable section
namespace BinaryShift
open MeasureTheory Set

variable {n : ℕ}

def phaseLaw (n : ℕ) : Measure (rotations × (Fin n → Phase)) :=
  rotationLaw.prod (Measure.pi (fun _ : Fin n => (volume : Measure Phase)))

instance phaseLaw_probability (n : ℕ) : IsProbabilityMeasure (phaseLaw n) := by
  unfold phaseLaw
  infer_instance

def phaseAct (d : Fin n → ℤ) (θ : Fin n → Phase) (p : rotations × (Fin n → Phase)) :
    rotations × (Fin n → Phase) :=
  (rotor * p.1, fun i => d i • θ i + p.2 i)

def toRest (θ : Fin n → Phase) (p : rotations × (Fin n → Phase)) : Rest n :=
  (p.1, fun i => circleCode (θ i) (p.2 i))

/-- The prescribed law, followed by one circle coding for each remaining block. -/
def circleTuple (θ : Fin n → Phase) (η : Measure Bits) :
    Fin (n+1) → Measure Bits :=
  Fin.cons (α := fun _ => Measure Bits) η (fun i => circleLaw (θ i))

@[simp] theorem circleTuple_zero (θ : Fin n → Phase) (η : Measure Bits) :
    circleTuple θ η 0 = η := Fin.cons_zero _ _

@[simp] theorem circleTuple_succ (θ : Fin n → Phase) (η : Measure Bits) (i : Fin n) :
    circleTuple θ η i.succ = circleLaw (θ i) := Fin.cons_succ _ _ _

instance circleTuple_probability (θ : Fin n → Phase) (η : Measure Bits)
    [IsProbabilityMeasure η] (i : Fin (n+1)) :
    IsProbabilityMeasure (circleTuple θ η i) := by
  cases i using Fin.cases with
  | zero => rw [circleTuple_zero]; infer_instance
  | succ i => rw [circleTuple_succ]; infer_instance

theorem circleTuple_stationary (θ : Fin n → Phase) {η : Measure Bits}
    (h : MeasurePreserving (shift 1) η η) (i : Fin (n+1)) :
    MeasurePreserving (shift 1) (circleTuple θ η i) (circleTuple θ η i) := by
  cases i using Fin.cases with
  | zero => rwa [circleTuple_zero]
  | succ i => rw [circleTuple_succ]; exact circleLaw_stationary _ _

theorem circleTuple_atomless {θ : Fin n → Phase} {η : Measure Bits}
    (hθ : ∀ i, DenseRange (fun k : ℕ => k • θ i)) (h : AtomlessFuture η)
    (i : Fin (n+1)) : AtomlessFuture (circleTuple θ η i) := by
  cases i using Fin.cases with
  | zero => rwa [circleTuple_zero]
  | succ i => rw [circleTuple_succ]; exact circleLaw_atomless (hθ i)

theorem measurePreserving_toRest (θ : Fin n → Phase) (η : Measure Bits) :
    MeasurePreserving (toRest θ) (phaseLaw n) (restLaw rotationLaw (circleTuple θ η)) := by
  rw [restLaw]
  simp only [circleTuple_succ]
  exact (MeasurePreserving.id rotationLaw).prod
    (measurePreserving_pi (fun _ => volume) _ (f := fun i => circleCode (θ i))
      (fun i => (measurable_circleCode (θ i)).measurePreserving _))

def restGaps (w : Fin (n+1) → ℤ) (i : Fin n) : ℤ := w i.succ - w (i.succ + 1)

theorem toRest_equivariant (θ : Fin n → Phase) (w : Fin (n+1) → ℤ) (hw : w 1 = 1) :
    Function.Semiconj (toRest θ) (phaseAct (restGaps w) θ) (restAct w) := by
  intro p
  apply Prod.ext
  · simp [toRest, phaseAct, restAct, hw]
  · funext i
    exact circleCode_add _ _ _

/-- An ergodic compact group translation descends to an ergodic transformation
on the entire auxiliary symbolic product. -/
theorem circleTuple_rest (θ : Fin n → Phase) (η : Measure Bits)
    (w : Fin (n+1) → ℤ) (hw : w 1 = 1)
    (he : Ergodic (phaseAct (restGaps w) θ) (phaseLaw n)) :
    Ergodic (restAct w) (restLaw rotationLaw (circleTuple θ η)) := by
  have hp := measurePreserving_toRest θ η
  refine ⟨?_, hp.preErgodic_of_preErgodic_semiconj he.toPreErgodic
    (toRest_equivariant θ w hw)⟩
  rw [restLaw]
  simp only [circleTuple_succ]
  exact (measurePreserving_mul_left rotationLaw (rotor ^ (w 1))).prod
    (measurePreserving_pi _ _ (f := fun i => shift (restGaps w i))
      (fun i => circleLaw_stationary _ _))

end BinaryShift
