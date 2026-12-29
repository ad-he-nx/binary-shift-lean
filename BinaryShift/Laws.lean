module

public import BinaryShift.Action
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section


/-!
Stationarity and the factor law in §2.2. The Haar measure on the compact
twist group is normalized on the entire group. The stationarity proof uses
all signed powers of the shift, including when a gap is negative.
-/

open MeasureTheory Set

noncomputable section
namespace BinaryShift

instance rotationsMeasurableSpace : MeasurableSpace rotations := borel rotations
instance rotationsBorelSpace : BorelSpace rotations := ⟨rfl⟩

def rotationCompact : TopologicalSpace.PositiveCompacts rotations :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Haar probability on the closure of the powers of four. -/
def rotationLaw : Measure rotations := Measure.haarMeasure rotationCompact

instance rotationLaw_probability : IsProbabilityMeasure rotationLaw :=
  ⟨Measure.haarMeasure_self (K₀ := rotationCompact)⟩

instance rotationLaw_haar : rotationLaw.IsHaarMeasure := by
  unfold rotationLaw
  infer_instance

/-- Distinguish the powers by their images in the characteristic-zero field. -/
theorem rotor_powers_injective : Function.Injective (fun n : ℕ => rotor ^ n) := by
  intro m n h
  have hc := congrArg (fun u : rotations => ((u.val.val : ℤ_[3]) : ℚ_[3])) h
  change (((four ^ m).val : ℤ_[3]) : ℚ_[3]) = (((four ^ n).val : ℤ_[3]) : ℚ_[3]) at hc
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hc
  change (((↑(4 : ℕ) : ℤ_[3]) ^ m : ℤ_[3]) : ℚ_[3]) =
    (((↑(4 : ℕ) : ℤ_[3]) ^ n : ℤ_[3]) : ℚ_[3]) at hc
  apply Nat.pow_right_injective (a := 4) (by decide)
  apply Nat.cast_injective (R := ℚ_[3])
  simpa only [PadicInt.coe_pow, PadicInt.coe_natCast, Nat.cast_pow] using hc

instance infinite_rotations : Infinite rotations :=
  Infinite.of_injective _ rotor_powers_injective

instance rotationLaw_noAtoms : NullSingletonClass rotationLaw := by
  constructor
  intro x
  rw [Measure.haar_singleton]
  by_contra hn
  have ht : rotationLaw univ = ⊤ := infinite_univ.meas_eq_top
    ⟨_, hn, fun y _ => (Measure.haar_singleton rotationLaw y).ge⟩
  exact measure_ne_top _ _ ht

theorem measurePreserving_shift {η : Measure Bits}
    (h : MeasurePreserving (shift 1) η η) (n : ℤ) :
    MeasurePreserving (shift n) η η := by
  let T : Bits ≃ᵐ Bits :=
    ⟨⟨shift 1, shift (-1), fun x => by simp [← shift_add], fun x => shift_cancel 1 x⟩,
      (continuous_shift _).measurable, (continuous_shift _).measurable⟩
  have hneg : MeasurePreserving (shift (-1)) η η := MeasurePreserving.symm T h
  have add {a b : ℤ} (ha : MeasurePreserving (shift a) η η)
      (hb : MeasurePreserving (shift b) η η) : MeasurePreserving (shift (a+b)) η η := by
    rw [show shift (a+b) = shift a ∘ shift b from funext (shift_add a b)]
    exact ha.comp hb
  induction n using Int.induction_on with
  | zero =>
    rw [show shift 0 = id from funext shift_zero]
    exact .id _
  | succ k ih => exact add ih h
  | pred k ih => simpa only [sub_eq_add_neg] using add ih hneg

variable {s : ℕ} [NeZero s]

instance carrierMeasurableSpace : MeasurableSpace (carrierSet s) := borel (carrierSet s)
instance carrierBorelSpace : BorelSpace (carrierSet s) := ⟨rfl⟩

/-- Pushforward to the embedded compact subset of the arithmetic quotient. -/
def carrierLaw (μ : Measure rotations) (η : Fin s → Measure Bits) :
    Measure (carrierSet s) := (μ.prod (Measure.pi η)).map parametrization

variable (μ : Measure rotations) [IsProbabilityMeasure μ]
    (η : Fin s → Measure Bits) [∀ i, IsProbabilityMeasure (η i)]

instance carrierLaw_probability : IsProbabilityMeasure (carrierLaw μ η) :=
  by unfold carrierLaw; infer_instance

omit [NeZero s] in
theorem measurePreserving_modelCoordinate (i : Fin s) :
    MeasurePreserving (fun p : Model s => p.2 i) (μ.prod (Measure.pi η)) (η i) :=
  (measurePreserving_eval η i).comp measurePreserving_snd

omit [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (η i)] in
theorem measurePreserving_parametrization :
    MeasurePreserving parametrization (μ.prod (Measure.pi η)) (carrierLaw μ η) :=
  parametrization.continuous.measurable.measurePreserving _

omit [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (η i)] in
theorem measurePreserving_parametrization_symm :
    MeasurePreserving parametrization.symm (carrierLaw μ η) (μ.prod (Measure.pi η)) :=
  MeasurePreserving.symm parametrization.toMeasurableEquiv (measurePreserving_parametrization μ η)

/-- The first coordinate has exactly the prescribed law. -/
theorem measurePreserving_readShift :
    MeasurePreserving readShift (carrierLaw μ η) (η 0) :=
  (measurePreserving_modelCoordinate μ η 0).comp (measurePreserving_parametrization_symm μ η)

variable [μ.IsMulLeftInvariant]

/-- Every diagonal parameter preserves the independent product on the model. -/
theorem measurePreserving_modelAct
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (w : Fin s → ℤ) :
    MeasurePreserving (modelAct w) (μ.prod (Measure.pi η)) (μ.prod (Measure.pi η)) :=
  (measurePreserving_mul_left μ (rotor ^ (w 1))).prod
    (measurePreserving_pi η η (f := fun i => shift (w i - w (i + 1)))
      (fun i => measurePreserving_shift (hinv i) _))

/-- The probability on the compact set is invariant. For weights of sum zero
`onCarrier_val` identifies this map with the actual diagonal action. -/
theorem measurePreserving_onCarrier
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (w : Fin s → ℤ) :
    MeasurePreserving (onCarrier w) (carrierLaw μ η) (carrierLaw μ η) :=
  (measurePreserving_parametrization μ η).comp
    ((measurePreserving_modelAct μ η hinv w).comp (measurePreserving_parametrization_symm μ η))

end BinaryShift
