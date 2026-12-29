module

public import BinaryShift.ProductEntropy
public import BinaryShift.CircleFamily

@[expose] public section


/-! # Exact directional entropy, Theorem 2(i) -/
noncomputable section
namespace BinaryShift
open MeasureTheory Entropy

variable {n : ℕ} {η : Measure Bits} [IsProbabilityMeasure η]

/-- Translation on the entire compact auxiliary group in direction w. -/
def phaseStep (w : Fin (n+1) → ℤ) (θ : Fin n → Phase)
    (p : rotations × (Fin n → Phase)) : rotations × (Fin n → Phase) :=
  (rotor ^ (w 1) * p.1, fun i => restGaps w i • θ i + p.2 i)

theorem ks_phase_product (hi : MeasurePreserving (shift 1) η η)
    (w : Fin (n+1) → ℤ) (θ : Fin n → Phase) (m : ℤ) :
    ks (η.prod (phaseLaw n)) (Prod.map (shift m) (phaseStep w θ)) = ks η (shift m) := by
  letI : MeasurableSpace (Multiplicative (Fin n → Phase)) := inferInstanceAs (MeasurableSpace (Fin n → Phase))
  letI : BorelSpace (Multiplicative (Fin n → Phase)) := ⟨BorelSpace.measurable_eq (α := (Fin n → Phase))⟩
  letI : SecondCountableTopology (Multiplicative (Fin n → Phase)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Phase))
  letI : T2Space (Multiplicative (Fin n → Phase)) := inferInstanceAs (T2Space (Fin n → Phase))
  letI : CompactSpace (Multiplicative (Fin n → Phase)) := inferInstanceAs (CompactSpace (Fin n → Phase))
  let v : Measure (Fin n → Phase) := Measure.pi (fun _ => volume)
  let ν : Measure (Multiplicative (Fin n → Phase)) := v
  have : v.IsAddLeftInvariant := by unfold v; infer_instance
  have : IsProbabilityMeasure v := by unfold v; infer_instance
  have : IsProbabilityMeasure ν := ‹IsProbabilityMeasure v›
  have : ν.IsMulLeftInvariant := ⟨fun x => map_add_left_eq_self v x.toAdd⟩
  let a : rotations × Multiplicative (Fin n → Phase) :=
    (rotor ^ (w 1), Multiplicative.ofAdd (fun i => restGaps w i • θ i))
  exact ks_rotation_product (rotationLaw.prod ν) (measurePreserving_shift hi m) a

theorem ks_carrier (hi : MeasurePreserving (shift 1) η η)
    (w : Fin (n+1) → ℤ) (θ : Fin n → Phase) :
    ks (carrierLaw rotationLaw (circleTuple θ η)) (onCarrier w) = ks η (shift (w 0 - w 1)) := by
  let m := w 0 - w 1
  let f := parametrization ∘ reassemble ∘ Prod.map (@id Bits) (toRest θ)
  let law := carrierLaw rotationLaw (circleTuple θ η)
  have hf : MeasurePreserving f (η.prod (phaseLaw n)) law := by
    have hr := measurePreserving_reassemble rotationLaw (circleTuple θ η)
    rw [circleTuple_zero] at hr
    exact (measurePreserving_parametrization _ _).comp
      (hr.comp ((MeasurePreserving.id η).prod (measurePreserving_toRest θ η)))
  have he : Function.Semiconj f (Prod.map (shift m) (phaseStep w θ)) (onCarrier w) := by
    intro x
    have e : toRest θ (phaseStep w θ x.2) = restAct w (toRest θ x.2) :=
      Prod.ext rfl (funext fun i => circleCode_add _ _ _)
    simp only [f, Function.comp_apply, onCarrier, Homeomorph.symm_apply_apply]
    change parametrization (reassemble (shift m x.1, toRest θ (phaseStep w θ x.2))) = _
    rw [e]
    exact congrArg parametrization (reassemble_equivariant w (x.1,toRest θ x.2))
  apply le_antisymm
  · rw [← ks_phase_product hi w θ (w 0 - w 1)]
    exact ks_factor hf (measurePreserving_onCarrier rotationLaw (circleTuple θ η)
      (circleTuple_stationary θ hi) w).measurable he
  · have hp : MeasurePreserving readShift law η := by
      simpa only [circleTuple_zero] using measurePreserving_readShift rotationLaw (circleTuple θ η)
    exact ks_factor hp (continuous_shift _).measurable (readShift_equivariant w)

theorem directional_entropy {r : ℕ} (hi : MeasurePreserving (shift 1) η η)
    (a : Parameters r) :
    ks (carrierLaw rotationLaw (circleFamily r η)) (onCarrier (weights a)) =
      (a.toAdd 0).natAbs * ks η (shift 1) := by
  rw [circleFamily, ks_carrier hi, weight_gap, ks_shift hi]

end BinaryShift
