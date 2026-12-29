module

public import BinaryShift.Directional

@[expose] public section


/-! The all-circle example has zero entropy for every element. -/
noncomputable section
namespace BinaryShift
open MeasureTheory Entropy

theorem ergodic_circleLaw_of_dense {θ : Phase} (hd : DenseRange (fun n : ℕ => n • θ)) :
    Ergodic (shift 1) (circleLaw θ) := by
  have he := ergodic_add_left_of_denseRange_nsmul hd (volume : Measure Phase)
  have hc : Function.Semiconj (circleCode θ) (θ + ·) (shift 1) :=
    fun x => by simpa using circleCode_add θ x 1
  have hp := (measurable_circleCode θ).measurePreserving volume
  exact ⟨circleLaw_stationary θ 1, hp.preErgodic_of_preErgodic_semiconj he.toPreErgodic hc⟩

theorem circle_entropy_zero (θ : Phase) : ks (circleLaw θ) (shift 1) = 0 := by
  letI : MeasurableSpace (Multiplicative Phase) := inferInstanceAs (MeasurableSpace Phase)
  letI : BorelSpace (Multiplicative Phase) := ⟨BorelSpace.measurable_eq (α := Phase)⟩
  letI : SecondCountableTopology (Multiplicative Phase) :=
    inferInstanceAs (SecondCountableTopology Phase)
  letI : CompactSpace (Multiplicative Phase) := inferInstanceAs (CompactSpace Phase)
  letI : T2Space (Multiplicative Phase) := inferInstanceAs (T2Space Phase)
  let ν : Measure (Multiplicative Phase) := (volume : Measure Phase)
  have : IsProbabilityMeasure ν := phase_probability
  have : ν.IsMulLeftInvariant := ⟨fun x => map_add_left_eq_self volume x.toAdd⟩
  let μ : Measure Bits := Measure.dirac (fun _ => false)
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hb := (bound_identity μ).add_rotation ν (MeasurePreserving.id μ)
    (Multiplicative.ofAdd θ)
  have snd : MeasurePreserving (Prod.snd : Bits × Multiplicative Phase → Multiplicative Phase)
      (μ.prod ν) ν := measurePreserving_snd
  have hc : MeasurePreserving (fun p : Bits × Multiplicative Phase => circleCode θ p.2.toAdd)
      (μ.prod ν) (circleLaw θ) :=
    ((measurable_circleCode θ).measurePreserving volume).comp snd
  apply ks_eq_zero
  apply hb.factor hc (continuous_shift _).measurable
  intro p
  change circleCode θ (θ + p.2.toAdd) = shift 1 (circleCode θ p.2.toAdd)
  simpa using circleCode_add θ p.2.toAdd 1

theorem all_circle_entropy_zero {r : ℕ} (θ : Phase) (a : Parameters r) :
    ks (carrierLaw rotationLaw (circleFamily r (circleLaw θ))) (onCarrier (weights a)) = 0 := by
  rw [directional_entropy (circleLaw_stationary θ 1), circle_entropy_zero, mul_zero]

end BinaryShift
