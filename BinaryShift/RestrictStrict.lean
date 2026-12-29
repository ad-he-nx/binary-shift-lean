module

public import BinaryShift.Clopen
public import BinaryShift.InterceptLaw
public import BinaryShift.RestrictUnique

@[expose] public section


/-!
# The minimal example after a finite-index restriction

The cosets in the compact rotation give relatively clopen minimal pieces.
A competing invariant law is absolutely continuous by averaging. Its
projection is invariant under the closed subgroup of translations, so
the entire stabilizer of its piece preserves the law.
-/
noncomputable section
namespace BinaryShift
open MeasureTheory Set Topology Filter Spectrum

variable {r : ℕ}

theorem clopen_component_support {μ : Measure (K r)} [IsProbabilityMeasure μ]
    {E : Set (K r)} (hc : IsClosed E) (hs : E ⊆ μ.support)
    (ho : IsOpen ((Subtype.val : μ.support → K r) ⁻¹' E)) :
    (component μ E).support = E := by
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp ho
  have hoff : μ.restrict Eᶜ V = 0 := by
    rw [Measure.restrict_apply hV.measurableSet]
    apply measure_mono_null _ Measure.measure_compl_support
    rintro y ⟨hy,hnot⟩ hy'
    have hh : (⟨y,hy'⟩ : μ.support) ∈ (Subtype.val : μ.support → K r) ⁻¹' V := hy
    rw [he] at hh
    exact hnot hh
  have hu : μ.support = (μ.restrict E).support ∪ (μ.restrict Eᶜ).support := by
    rw [← Measure.support_add, Measure.restrict_add_restrict_compl hc.measurableSet]
  unfold component
  apply Subset.antisymm
  · exact Measure.smul_absolutelyContinuous.support_mono.trans
      (Measure.support_subset_of_isClosed hc (ae_restrict_mem hc.measurableSet))
  · apply Subset.trans _ (Measure.absolutelyContinuous_smul
      (ENNReal.inv_ne_zero.mpr (measure_ne_top μ E))).support_mono
    intro x hx
    have hh : (⟨x,hs hx⟩ : μ.support) ∈ (Subtype.val : μ.support → K r) ⁻¹' E := hx
    rw [← he] at hh
    have hm := hs hx
    rw [hu] at hm
    exact hm.resolve_right (Measure.subset_compl_support_of_isOpen hV hoff hh)

variable {θ : Phase}
local notation "π₀" => jointIntercept (jointAngles r θ)
local notation "μ₀" => realization r (circleLaw θ)
local notation "d₀" => (fun a : Parameters r => torusShift (jointAngles r θ) (weights a))

variable (hd : DenseRange (fun k : ℕ => k • θ)) (H : Subgroup (Parameters r))
  [H.FiniteIndex] {x : K r} (hx : x ∈ (realization r (circleLaw θ)).support)
include hd hx

theorem restricted_step_iff (a : Parameters r) {y : K r} (hy : y ∈ restrictedOrbitClosure H x) :
    translate a y ∈ restrictedOrbitClosure H x ↔ d₀ a ∈ restrictedTorus θ H := by
  have hi : StrictLaw translate (carrierLaw rotationLaw (circleFamily r (circleLaw θ))) := circle_strict r hd
  have ho := restrictedOrbitClosure_eq hd H hx
  rw [ho] at hy
  rw [ho]
  have hy' : y ∈ jointSupport (jointAngles r θ) := by
    rw [← circleFamily_support]
    exact hy.1
  have he : π₀ (translate a y) = d₀ a + π₀ y :=
    jointIntercept_equivariant _ (jointAngles_forward r hd) _ _ hy'
  rw [mem_inter_iff, and_iff_right (hi.mapsTo a hy.1), mem_setOf_eq, he, add_sub_assoc]
  constructor
  · intro hm
    simpa only [add_sub_cancel_right] using (restrictedTorus θ H).sub_mem hm hy.2
  · intro hm
    exact (restrictedTorus θ H).add_mem hm hy.2

theorem restricted_stabilizes (a : Parameters r) (ha : d₀ a ∈ restrictedTorus θ H) :
    translate a ⁻¹' restrictedOrbitClosure H x = restrictedOrbitClosure H x := by
  have hneg : d₀ a⁻¹ ∈ restrictedTorus θ H := by
    change torusHom (jointAngles r θ) (-Additive.ofMul a) ∈ _
    rw [map_neg]
    exact (restrictedTorus θ H).neg_mem ha
  ext y
  constructor
  · intro hy
    have hh := (restricted_step_iff hd H hx a⁻¹ (y := translate a y) hy).mpr hneg
    simpa only [← translate_mul, inv_mul_cancel, translate_one] using hh
  · intro hy
    exact (restricted_step_iff hd H hx a hy).mpr ha

/-- In the minimal example of Section 2.5 the pieces for every finite-index
subgroup are relatively clopen. Each carries its normalized restriction as
the unique invariant probability and every restricted orbit there is dense. -/
theorem finite_index_strict :
    let E := restrictedOrbitClosure H x
    IsClopen ((Subtype.val : (μ₀).support → K r) ⁻¹' E) ∧
    IsProbabilityMeasure (component μ₀ E) ∧
    (component μ₀ E).support = E ∧
    StrictLaw (fun a : H => translate a.val) (component μ₀ E) := by
  let E := restrictedOrbitClosure H x
  have hc : IsClosed E := isClosed_closure
  have hs : E ⊆ (μ₀).support := restrictedOrbitClosure_subset hd H hx
  have ho := restrictedOrbitClosure_clopen hd H hx
  have hu := clopen_component_support hc hs ho.isOpen
  have hxE : x ∈ E := by
    refine subset_closure (mem_range.mpr ⟨(1 : H), ?_⟩)
    exact translate_one x
  have hp : μ₀ E ≠ 0 := by
    intro hz
    rw [component, Measure.restrict_eq_zero.mpr hz, smul_zero, Measure.support_zero] at hu
    exact (hu ▸ hxE : x ∈ (∅ : Set (K r)))
  have hi : StrictLaw translate μ₀ := circle_strict r hd
  have hsH (a : H) : translate a.val ⁻¹' E = E := by
    apply restricted_stabilizes hd H hx
    change d₀ a.val ∈ (restrictedTorus θ H : Set (Torus (r+3)))
    rw [restrictedTorus_coe]
    exact subset_closure (mem_range_self a)
  refine ⟨ho, ⟨?_⟩, hu, ?_, ?_, ?_, ?_⟩
  · rw [component, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hp (measure_ne_top μ₀ E)]
  · intro a
    have hh := (hi.invariant a.val).restrict_preimage hc.measurableSet
    rw [hsH a] at hh
    exact hh.smul_measure _
  · rw [hu]
    intro a y hy
    exact show y ∈ translate a.val ⁻¹' E from (hsH a).symm ▸ hy
  · rw [hu]
    intro y hy
    exact restrictedOrbitClosure_minimal hd H hx hy
  · rw [hu]
    intro ρ hpρ hρ hr
    have hac := finite_index_ac hi translate_one translate_mul H ρ
      (Filter.mem_of_superset hρ hs) hr
    refine restrict_unique hi translate_one translate_mul H hc.measurableSet hp hs ?_ ρ hρ hr ?_
    · intro a
      by_cases ha : d₀ a ∈ restrictedTorus θ H
      · exact Or.inl (restricted_stabilizes hd H hx a ha)
      · exact Or.inr (Set.disjoint_left.mpr fun _ hy hy' =>
          ha ((restricted_step_iff hd H hx a hy').mp hy))
    · intro a ha
      apply invariant_under_step_closure hd H hac hr
      rw [← restrictedTorus_coe]
      exact (restricted_step_iff hd H hx a hxE).mp (show x ∈ translate a ⁻¹' E by rwa [ha])

end BinaryShift
