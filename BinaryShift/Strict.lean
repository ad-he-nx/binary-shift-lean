module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section


/-!
Minimality and unique ergodicity for an almost one-to-one extension of a
dense family of compact group translations. The proof of minimality uses
compactness of each orbit closure and the conull set of singleton fibres.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set Topology Filter

variable {A G X : Type}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Invariance under a dense family of translations implies invariance under
the entire group. Testing bounded continuous functions makes the passage to
the closure valid for arbitrary Borel probabilities. -/
theorem invariant_of_dense (ρ : Measure G) [IsProbabilityMeasure ρ]
    {d : A → G} (hd : DenseRange d)
    (hi : ∀ a, ρ.map (fun x => d a + x) = ρ) : ρ.IsAddLeftInvariant := by
  constructor
  intro g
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
  refine hd.induction_on (p := fun y => (∫ x, f (y + x) ∂ρ) = ∫ x, f x ∂ρ) g
    (isClosed_eq hc continuous_const) (fun a => ?_)
  rw [← he, hi]

theorem haar_unique_of_dense (ν ρ : Measure G) [IsProbabilityMeasure ν]
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ρ] {d : A → G} (hd : DenseRange d)
    (hi : ∀ a, ρ.map (fun x => d a + x) = ρ) : ρ = ν := by
  haveI := invariant_of_dense ρ hd hi
  have he := Measure.isAddInvariant_eq_smul_of_compactSpace ρ ν
  have hs := congrArg (fun μ : Measure G => μ univ) he
  simp only [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hs
  have hscalar : ρ.addHaarScalarFactor ν = 1 := ENNReal.coe_injective (by simpa using hs.symm)
  rw [he, hscalar, one_smul]

variable [TopologicalSpace X] [MeasurableSpace X]

/-- The probability is invariant, every orbit in its support is dense there,
and every invariant probability carried by that support equals it. -/
structure StrictLaw (T : A → X → X) (μ : Measure X) : Prop where
  invariant : ∀ a, MeasurePreserving (T a) μ μ
  mapsTo : ∀ a, MapsTo (T a) μ.support μ.support
  minimal : ∀ x ∈ μ.support, closure (range fun a => T a x) = μ.support
  unique : ∀ ρ : Measure X, IsProbabilityMeasure ρ → μ.support ∈ ae ρ →
    (∀ a, MeasurePreserving (T a) ρ ρ) → ρ = μ

variable [BorelSpace X] [CompactSpace X]

/-- A measurable coding of Haar probability, complemented by a continuous
factor on the support with almost surely singleton fibres, gives a strictly
ergodic topological model. -/
theorem strictLaw_of_translation {T : A → X → X} {μ : Measure X} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure] {d : A → G} (hd : DenseRange d)
    {f : G → X} (hf : MeasurePreserving f ν μ)
    {π : X → G} (hπ : Measurable π) (hc : ContinuousOn π μ.support)
    (hs : ∀ᵐ g ∂ν, ∀ x ∈ μ.support, π x = g → f g = x)
    (hi : ∀ a, MeasurePreserving (T a) μ μ)
    (ht : ∀ a, MapsTo (T a) μ.support μ.support)
    (he : ∀ a, ∀ x ∈ μ.support, π (T a x) = d a + π x) :
    StrictLaw T μ := by
  refine ⟨hi, ht, ?_, ?_⟩
  · intro x hx
    let C := closure (range fun a => T a x)
    have hC : IsClosed C := isClosed_closure
    have hu : C ⊆ μ.support := Measure.isClosed_support.closure_subset_iff.mpr
      (range_subset_iff.mpr fun a => ht a hx)
    have hπC : IsClosed (π '' C) :=
      (hC.isCompact.image_of_continuousOn (hc.mono hu)).isClosed
    have hsC (g : G) : g ∈ π '' C := by
      have h := (Homeomorph.addRight (π x)).surjective.denseRange.comp hd
        (Homeomorph.addRight (π x)).continuous
      exact h.induction_on (p := fun y => y ∈ π '' C) g hπC
        (fun a => ⟨T a x, subset_closure (mem_range_self a), he a x hx⟩)
    refine Subset.antisymm hu (Measure.support_subset_of_isClosed hC ?_)
    rw [← hf.map_eq]
    apply (ae_map_iff hf.measurable.aemeasurable hC.measurableSet).mpr
    filter_upwards [hs] with g hg
    obtain ⟨y,hy,hg'⟩ := hsC g
    rw [hg y (hu hy) hg']
    exact hy
  · intro ρ hρ hK hinv
    haveI : IsProbabilityMeasure (ρ.map π) :=
      by infer_instance
    have hproj : ρ.map π = ν := by
      refine haar_unique_of_dense ν _ hd (fun a => ?_)
      rw [Measure.map_map (g := fun x => d a + x) (continuous_const.add continuous_id).measurable hπ]
      calc
        _ = ρ.map (π ∘ T a) := Measure.map_congr <| by
          filter_upwards [hK] with x hx using (he a x hx).symm
        _ = ρ.map π := by rw [← Measure.map_map hπ (hinv a).measurable, (hinv a).map_eq]
    have hall : ∀ᵐ g ∂ρ.map π, ∀ x ∈ μ.support, π x = g → f g = x := hproj.symm ▸ hs
    have heq : f ∘ π =ᶠ[ae ρ] id := by
      filter_upwards [hK, ae_of_ae_map hπ.aemeasurable hall] with x hx hg using hg x hx rfl
    rw [← hf.map_eq, ← hproj, Measure.map_map hf.measurable hπ, Measure.map_congr heq, Measure.map_id]

end BinaryShift
