module

public import BinaryShift.Minimal

@[expose] public section


/-!
The minimal example under finite-index restriction. The subgroup of
translations closes to an open subgroup of the compact group of phases.
Every restricted orbit closure is exactly the pullback of a coset.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set Topology Spectrum

variable {r : ℕ} {θ : Phase}

/-- The closure of the translations from the restricted acting group. -/
def restrictedTorus (θ : Phase) (H : Subgroup (Parameters r)) : AddSubgroup (Torus (r+3)) :=
  (H.toAddSubgroup.map (torusHom (jointAngles r θ))).topologicalClosure

theorem restrictedTorus_coe (θ : Phase) (H : Subgroup (Parameters r)) :
    (restrictedTorus θ H : Set (Torus (r+3))) =
      closure (range fun a : H => torusShift (jointAngles r θ) (weights a.val)) := by
  rw [restrictedTorus, AddSubgroup.topologicalClosure_coe]
  congr 1
  ext y
  exact ⟨fun ⟨a,ha,he⟩ => ⟨⟨a.toMul,ha⟩,he⟩,
    fun ⟨a,ha⟩ => ⟨Additive.ofMul a.val,a.property,ha⟩⟩

theorem restrictedTorus_closed (θ : Phase) (H : Subgroup (Parameters r)) :
    IsClosed (restrictedTorus θ H : Set (Torus (r+3))) :=
  AddSubgroup.isClosed_topologicalClosure _

def restrictedOrbitClosure (H : Subgroup (Parameters r)) (x : carrierSet (r+3)) :
    Set (carrierSet (r+3)) := closure (range fun a : H => onCarrier (weights a.val) x)

variable (hd : DenseRange (fun k : ℕ => k • θ)) (H : Subgroup (Parameters r)) [H.FiniteIndex]
include hd

theorem restrictedTorus_finiteIndex : (restrictedTorus θ H).FiniteIndex := by
  let D := restrictedTorus θ H
  haveI : IsClosed (D : Set (Torus (r+3))) := restrictedTorus_closed _ _
  let f (a : Parameters r) : Torus (r+3) ⧸ D :=
    QuotientAddGroup.mk (torusShift (jointAngles r θ) (weights a))
  have hd' : DenseRange f := QuotientAddGroup.mk_surjective.denseRange.comp
    (jointAngles_dense r hd) QuotientAddGroup.continuous_mk
  let g (a : Parameters r ⧸ H) := f a.out
  have hsub : range f ⊆ range g := by
    rintro _ ⟨a,rfl⟩
    refine ⟨QuotientGroup.mk a, ?_⟩
    obtain ⟨b,hb⟩ := QuotientGroup.mk_out_eq_mul H a
    unfold g
    rw [hb]
    symm
    apply QuotientAddGroup.eq.mpr
    let T := torusHom (jointAngles r θ)
    change -T (Additive.ofMul a) + T (Additive.ofMul a + Additive.ofMul b.val) ∈ D
    rw [map_add, neg_add_cancel_left]
    exact AddSubgroup.le_topologicalClosure _ ⟨Additive.ofMul b.val,b.property,rfl⟩
  have hsurj : Function.Surjective g := by
    intro z
    exact closure_minimal hsub (finite_range g).isClosed (hd' z)
  exact AddSubgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective g hsurj)

theorem restrictedTorus_clopen : IsClopen (restrictedTorus θ H : Set (Torus (r+3))) := by
  let D := restrictedTorus θ H
  haveI : IsClosed (D : Set (Torus (r+3))) := restrictedTorus_closed _ _
  haveI : D.FiniteIndex := restrictedTorus_finiteIndex hd H
  have he : (D : Set (Torus (r+3))) = (QuotientAddGroup.mk' D) ⁻¹' {0} := by
    ext x
    change x ∈ D ↔ (QuotientAddGroup.mk' D) x = 0
    rw [← map_zero (QuotientAddGroup.mk' D), eq_comm]
    simpa using (QuotientAddGroup.eq (s := D) (a := 0) (b := x)).symm
  refine ⟨restrictedTorus_closed _ _, ?_⟩
  change IsOpen (D : Set (Torus (r+3)))
  rw [he]
  exact (isOpen_discrete _).preimage QuotientAddGroup.continuous_mk

theorem restrictedTorus_contains_phases (z : Blocks r → Phase) :
    (0,z) ∈ restrictedTorus θ H := by
  have hc : Continuous (fun t : Blocks r → Phase => ((0,t) : Torus (r+3))) :=
    continuous_const.prodMk continuous_id
  have he := ((restrictedTorus_clopen hd H).preimage hc).eq_univ
    ⟨0, (restrictedTorus θ H).zero_mem⟩
  exact (Set.eq_univ_iff_forall.mp he) z

variable {x : carrierSet (r+3)}
  (hx : x ∈ (carrierLaw rotationLaw (circleFamily r (circleLaw θ))).support)
include hx

/-- The pullback description includes every point in each boundary fibre.
Almost every fibre is a singleton, and the supporting coset is open. -/
theorem restrictedOrbitClosure_eq :
    restrictedOrbitClosure H x =
      (carrierLaw rotationLaw (circleFamily r (circleLaw θ))).support ∩
        {y | jointIntercept (jointAngles r θ) y - jointIntercept (jointAngles r θ) x ∈
          restrictedTorus θ H} := by
  letI : CompactSpace (carrierSet (r+3)) := parametrization.compactSpace
  let q := jointAngles r θ
  let π := jointIntercept q
  let μ := carrierLaw rotationLaw (circleFamily r (circleLaw θ))
  let C := restrictedOrbitClosure H x
  let D := restrictedTorus θ H
  let V := (fun z => z - π x) ⁻¹' (D : Set (Torus (r+3)))
  have hV : IsClopen V := (restrictedTorus_clopen hd H).preimage
    (continuous_id.sub continuous_const)
  have hc : ContinuousOn π μ.support := by
    rw [show μ.support = jointSupport q from circleFamily_support _ _]
    exact continuousOn_jointIntercept q (jointAngles_forward r hd)
  have hC : IsClosed C := isClosed_closure
  have he (a : H) :
      π (onCarrier (weights a.val) x) = torusShift q (weights a.val) + π x := by
    rw [circleFamily_support] at hx
    exact jointIntercept_equivariant q (jointAngles_forward r hd) _ _ hx
  have hsub : C ⊆ μ.support ∩ π ⁻¹' V := by
    apply (hc.preimage_isClosed_of_isClosed Measure.isClosed_support hV.isClosed).closure_subset_iff.mpr
    rintro _ ⟨a,rfl⟩
    refine ⟨(circle_strict r hd).mapsTo a.val hx, ?_⟩
    change π (onCarrier (weights a.val) x) - π x ∈ D
    rw [he, add_sub_cancel_right]
    exact AddSubgroup.le_topologicalClosure _ ⟨Additive.ofMul a.val,a.property,rfl⟩
  have hproj : V ⊆ π '' C := by
    have him : IsClosed (π '' C) :=
      (hC.isCompact.image_of_continuousOn (hc.mono (hsub.trans inter_subset_left))).isClosed
    intro z hz
    change z - π x ∈ (restrictedTorus θ H : Set (Torus (r+3))) at hz
    rw [restrictedTorus_coe] at hz
    have hcl := him.preimage (continuous_id.add (continuous_const (y := π x)))
    have hmem : z - π x + π x ∈ π '' C := by
      apply hcl.closure_subset_iff.mpr _ hz
      rintro _ ⟨a,rfl⟩
      exact ⟨_, subset_closure (mem_range_self a), he a⟩
    rwa [sub_add_cancel] at hmem
  have hs : μ.support ⊆ C ∪ (μ.support ∩ π ⁻¹' Vᶜ) := by
    have hU := hC.union (hc.preimage_isClosed_of_isClosed Measure.isClosed_support
      hV.isOpen.isClosed_compl)
    apply Measure.support_subset_of_isClosed hU
    have hp : MeasurePreserving (fun g : Torus (r+3) => phaseFactor q g)
        (torusLaw (r+3)) μ := by
      unfold μ
      rw [← jointAngles_family]
      exact measurePreserving_phaseFactor q
    have hs : μ.support = jointSupport q := circleFamily_support _ _
    let U := C ∪ (μ.support ∩ π ⁻¹' Vᶜ)
    change U ∈ ae μ
    rw [← hp.map_eq]
    apply (ae_map_iff hp.measurable.aemeasurable hU.measurableSet).mpr
    filter_upwards [jointIntercept_singleton_ae q] with g hg
    by_cases h : g ∈ V
    · obtain ⟨z,hz,hzy⟩ := hproj h
      rw [hg z (hs ▸ (hsub hz).1) hzy]
      exact Or.inl hz
    · right
      constructor
      · rw [hs]
        intro i
        simp only [phaseFactor, Homeomorph.symm_apply_apply]
        exact circleCode_mem _ _
      · have hf : π (phaseFactor q g) = g := by
          simp only [π, phaseFactor, jointIntercept, Homeomorph.symm_apply_apply]
          exact Prod.ext rfl (funext fun i => intercept_circleCode _ (jointAngles_forward r hd i) _)
        change π (phaseFactor q g) ∉ V
        rwa [hf]
  refine Subset.antisymm hsub ?_
  rintro y ⟨hy,hv⟩
  exact (hs hy).resolve_right (fun h => h.2 hv)

theorem restrictedOrbitClosure_subset :
    restrictedOrbitClosure H x ⊆
      (carrierLaw rotationLaw (circleFamily r (circleLaw θ))).support := by
  rw [restrictedOrbitClosure_eq hd H hx]
  exact inter_subset_left

theorem restrictedOrbitClosure_clopen :
    IsClopen ((Subtype.val :
      (carrierLaw rotationLaw (circleFamily r (circleLaw θ))).support → carrierSet (r+3)) ⁻¹'
        restrictedOrbitClosure H x) := by
  let S := (carrierLaw rotationLaw (circleFamily r (circleLaw θ))).support
  let π := jointIntercept (jointAngles r θ)
  have hc : ContinuousOn π S := by
    unfold S
    rw [circleFamily_support]
    exact continuousOn_jointIntercept _ (jointAngles_forward r hd)
  have he : (Subtype.val : S → carrierSet (r+3)) ⁻¹' restrictedOrbitClosure H x =
      (fun z : S => π z.val - π x) ⁻¹' (restrictedTorus θ H : Set (Torus (r+3))) := by
    rw [restrictedOrbitClosure_eq hd H hx]
    ext z
    exact ⟨fun h => h.2, fun h => ⟨z.property, h⟩⟩
  rw [he]
  exact (restrictedTorus_clopen hd H).preimage
    ((continuousOn_iff_continuous_restrict.mp hc).sub continuous_const)

theorem restrictedOrbitClosure_minimal {y : carrierSet (r+3)}
    (hy : y ∈ restrictedOrbitClosure H x) :
    restrictedOrbitClosure H y = restrictedOrbitClosure H x := by
  rw [restrictedOrbitClosure_eq hd H hx] at hy
  rw [restrictedOrbitClosure_eq hd H hy.1, restrictedOrbitClosure_eq hd H hx]
  have h := hy.2
  ext z
  simp only [mem_inter_iff, mem_setOf_eq]
  refine and_congr_right (fun _ => ⟨fun hz => ?_, fun hz => ?_⟩)
  · simpa only [sub_add_sub_cancel] using (restrictedTorus θ H).add_mem hz h
  · simpa only [sub_sub_sub_cancel_right] using (restrictedTorus θ H).sub_mem hz h

end BinaryShift
