module

public import BinaryShift.PaperSpectrum

@[expose] public section


/-!
For a measure dominated by the circle extension, its projection to the
joint intercept determines the law. Invariance on that group extends to
every translation in the closure of the restricted steps.
-/
noncomputable section
namespace BinaryShift
open MeasureTheory Set Topology Filter Spectrum

variable {A G X : Type}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]


theorem projected_translation (ρ : Measure G) [IsProbabilityMeasure ρ]
    {d : A → G} (hi : ∀ a, ρ.map (fun x => d a + x) = ρ)
    {g : G} (hg : g ∈ closure (range d)) : ρ.map (fun x => g + x) = ρ := by
  haveI : IsProbabilityMeasure (ρ.map (fun x => g + x)) :=
    by infer_instance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have he (y : G) : (∫ x, f x ∂ρ.map (fun x => y + x)) = ∫ x, f (y + x) ∂ρ :=
    integral_map (continuous_const.add continuous_id).measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  rw [he]
  have hc : Continuous (fun y => ∫ x, f (y + x) ∂ρ) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := ρ)
        (f := fun y x => f (y + x))
        (f.continuous.comp (continuous_fst.add continuous_snd)) isCompact_univ)
  refine (isClosed_eq hc (continuous_const (y := ∫ x, f x ∂ρ))).closure_subset_iff.mpr ?_ hg
  rintro _ ⟨a,rfl⟩
  change (∫ x, f (d a + x) ∂ρ) = _
  rw [← he, hi]

variable {r : ℕ} {θ : Phase}
local notation "π₀" => jointIntercept (jointAngles r θ)
local notation "μ₀" => realization r (circleLaw θ)
local notation "d₀" => (fun a : Parameters r => torusShift (jointAngles r θ) (weights a))

theorem intercept_translation (hd : DenseRange (fun k : ℕ => k • θ))
    {ρ : Measure (K r)} (hac : ρ ≪ μ₀) (a : Parameters r) :
    (ρ.map π₀).map (fun x => d₀ a + x) = (ρ.map (translate a)).map π₀ := by
  have h := jointAngles_forward r hd
  have hm := measurable_jointIntercept _ h
  have hi : StrictLaw translate μ₀ := circle_strict r hd
  rw [Measure.map_map (g := fun x => d₀ a + x) (continuous_const.add continuous_id).measurable hm,
    Measure.map_map hm (hi.invariant a).measurable]
  have hs : ∀ᵐ x ∂ρ, x ∈ jointSupport (jointAngles r θ) := by
    rw [← circleFamily_support]
    exact hac.ae_le Measure.support_mem_ae
  apply Measure.map_congr
  filter_upwards [hs] with x hx using (jointIntercept_equivariant _ h (weights a) x hx).symm

theorem lift_intercept (hd : DenseRange (fun k : ℕ => k • θ))
    {ρ : Measure (K r)} (hac : ρ ≪ μ₀) :
    (ρ.map π₀).map (phaseFactor (jointAngles r θ)) = ρ := by
  have h := jointAngles_forward r hd
  have hp := measurePreserving_phaseFactor (jointAngles r θ)
  erw [Measure.map_map hp.measurable (measurable_jointIntercept _ h)]
  have he : phaseFactor (jointAngles r θ) ∘ π₀ =ᶠ[ae ρ] id := by
    apply hac.ae_eq
    unfold realization
    rw [← jointAngles_family]
    exact phaseFactor_jointIntercept_ae _ h
  rw [Measure.map_congr he, Measure.map_id]

theorem invariant_under_step_closure (hd : DenseRange (fun k : ℕ => k • θ))
    (H : Subgroup (Parameters r))
    {ρ : Measure (K r)} [IsProbabilityMeasure ρ] (hac : ρ ≪ μ₀)
    (hr : ∀ a : H, MeasurePreserving (translate a.val) ρ ρ)
    (a : Parameters r) (ha : d₀ a ∈ closure (range fun b : H => d₀ b.val)) :
    ρ.map (translate a) = ρ := by
  haveI : IsProbabilityMeasure (ρ.map π₀) :=
    by infer_instance
  have hi : StrictLaw translate μ₀ := circle_strict r hd
  have hac' : ρ.map (translate a) ≪ μ₀ := by
    have h := hac.map (hi.invariant a).measurable
    rwa [(hi.invariant a).map_eq] at h
  have hproj : (ρ.map (translate a)).map π₀ = ρ.map π₀ := by
    rw [← intercept_translation hd hac a]
    refine projected_translation _ (fun b => ?_) ha
    rw [intercept_translation hd hac, (hr b).map_eq]
  rw [← lift_intercept hd hac', hproj, lift_intercept hd hac]

end BinaryShift
