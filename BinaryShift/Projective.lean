module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Topology.Separation.CountableSeparatingOn

@[expose] public section


/-!
# Equivariant maps and recurrent projective points

The dynamical assertion of Proposition 7 holds for any second countable
Hausdorff target in which recurrent points of each element are fixed.
The projective hypothesis in Section 4 implies this condition by considering
a subsequence of positive powers returning to the starting point.

We use the formulation of ergodicity for sets that are invariant modulo
null sets under each group element. Thus the exceptional set in equivariance
may depend on the element, and no topology on the acting group is needed.
-/

open MeasureTheory Set Filter Topology TopologicalSpace

namespace BinaryShift

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] {μ : Measure X} [IsProbabilityMeasure μ]
  [MeasurableSpace Y] [TopologicalSpace Y] [SecondCountableTopology Y]
  [OpensMeasurableSpace Y] [MulAction G Y]

/-- Every measurable equivariant image of a probability-preserving action
is recurrent almost everywhere under each fixed element. -/
theorem ae_recurrent_of_equivariant [SMulInvariantMeasure G X μ]
    {f : X → Y} (hf : Measurable f)
    (he : ∀ g : G, ∀ᵐ x ∂μ, f (g • x) = g • f x) (g : G) :
    ∀ᵐ x ∂μ, ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun j => g ^ n j • f x) atTop (𝓝 (f x)) := by
  have hp : MeasurePreserving (fun x : X => g • x) μ μ := by
    refine ⟨measurable_const_smul g, ?_⟩
    ext1 S hS
    rw [Measure.map_apply (measurable_const_smul g) hS, measure_preimage_smul]
  have hr : ∀ U ∈ countableBasis Y, ∀ᵐ x ∂μ, f x ∈ U →
      ∃ᶠ n : ℕ in atTop, f (g ^ n • x) ∈ U := by
    intro U hU
    have H := hp.conservative.ae_mem_imp_frequently_image_mem
      (hf (isOpen_of_mem_countableBasis hU).measurableSet).nullMeasurableSet
    simpa only [mem_preimage, smul_iterate_apply] using H
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, f (g ^ n • x) = g ^ n • f x :=
    ae_all_iff.mpr fun n => he (g ^ n)
  filter_upwards [(ae_ball_iff (countable_countableBasis Y)).mpr hr, hall] with x hx heq
  have hc : MapClusterPt (f x) atTop (fun n : ℕ => g ^ n • f x) := by
    refine mapClusterPt_iff_frequently.mpr fun U hU => ?_
    obtain ⟨V,hV,hxV,hVU⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hU
    exact (hx V hV hxV).mono fun n hn => hVU (by rw [← heq n]; exact hn)
  exact MapClusterPt.tendsto_subseq hc

/-- Proposition 7. A measurable map equivariant almost everywhere for
each element of an ergodic action is almost surely constant if every point
recurrent under a nonidentity target transformation is fixed by it. -/
theorem projective_ae_constant [ErgodicSMul G X μ] [T2Space Y]
    {f : X → Y} (hf : Measurable f)
    (he : ∀ g : G, ∀ᵐ x ∂μ, f (g • x) = g • f x)
    (hfix : ∀ g : G, g ≠ 1 → ∀ y : Y, ∀ n : ℕ → ℕ, StrictMono n →
      Tendsto (fun j => g ^ n j • y) atTop (𝓝 y) → g • y = y) :
    ∃ y : Y, ∀ᵐ x ∂μ, f x = y := by
  obtain ⟨x₀,_⟩ := nonempty_of_measure_ne_zero (show μ univ ≠ 0 by simp)
  haveI : Nonempty Y := ⟨f x₀⟩
  have hi (g : G) : ∀ᵐ x ∂μ, f (g • x) = f x := by
    by_cases hg : g = 1
    · simp [hg]
    filter_upwards [he g, ae_recurrent_of_equivariant hf he g] with x hx hr
    obtain ⟨n,hn,ht⟩ := hr
    exact hx.trans (hfix g hg (f x) n hn ht)
  refine exists_eventuallyEq_const_of_forall_separating (f := f) IsOpen fun U hU => ?_
  apply (eventuallyEmptyOrUniv_iff (s := f ⁻¹' U)).mp
  refine ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G)
    (hf hU.measurableSet) fun g => ?_
  filter_upwards [hi g] with x hx
  change (f (g • x) ∈ U) ↔ (f x ∈ U)
  rw [hx]

/-- The projective limit condition of Section 4 suffices even if one
only assumes it for exponents tending to positive infinity. -/
theorem projective_limit_ae_constant [ErgodicSMul G X μ] [T2Space Y]
    {f : X → Y} (hf : Measurable f)
    (he : ∀ g : G, ∀ᵐ x ∂μ, f (g • x) = g • f x)
    (hlim : ∀ g : G, g ≠ 1 → ∀ y z : Y, ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun j => g ^ n j • y) atTop (𝓝 z) → g • z = z) :
    ∃ y : Y, ∀ᵐ x ∂μ, f x = y :=
  projective_ae_constant hf he fun g hg y n hn => hlim g hg y y n hn.tendsto_atTop

end BinaryShift
