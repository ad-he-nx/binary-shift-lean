module

public import BinaryShift.RotorErgodic
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section


/-!
# Choosing jointly ergodic auxiliary circle rotations

For each open target the angles which hit it at some time are open and dense.
At a large return time of the compact 3-adic rotation, a perturbation of size
at most 1/k in each angle suffices to hit all prescribed circle coordinates.
The Baire theorem supplies a single choice working on a countable base.
-/

noncomputable section
namespace BinaryShift

open MeasureTheory Set TopologicalSpace Filter Topology

/-- Solve k d xₖ = y on the unit circle, with xₖ tending to a prescribed x. -/
theorem approximate_angles (x y : UnitAddCircle) (d : ℤ) (hd : d ≠ 0) :
    ∃ a : ℕ → UnitAddCircle, Tendsto a atTop (𝓝 x) ∧
      ∀ k : ℕ, 0 < k → (k : ℤ) • (d • a k) = y := by
  choose z hz he using fun k : ℕ => AddCircle.eq_coe_Ico (y - (k : ℤ) • (d • x))
  let δ : ℕ → ℝ := fun k => z k / (k : ℝ) / (d : ℝ)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hδ : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs]
    simp only [δ, abs_div, abs_of_nonneg (hz k).1, Nat.abs_cast]
    have hz0 := (hz k).1
    refine (div_le_self (by positivity) ?_).trans
      (div_le_div_of_nonneg_right (hz k).2.le (by positivity))
    exact_mod_cast (show 1 ≤ |d| by have h := abs_pos.mpr hd; omega)
  let a := fun k : ℕ => x + (δ k : UnitAddCircle)
  refine ⟨a, ?_, ?_⟩
  · have hq : Continuous (fun t : ℝ => (t : UnitAddCircle)) := AddCircle.continuous_mk' _
    have ht := (tendsto_const_nhds (x := x)).add ((hq.tendsto 0).comp hδ)
    simpa only [a, Function.comp_def, AddCircle.coe_zero, add_zero] using ht
  · intro k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    have hh : (k : ℤ) • (d • δ k) = z k := by
      simp only [δ, zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hd',
        mul_div_cancel₀ _ hk']
    unfold a
    rw [smul_add, smul_add, ← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul,
      hh, he, add_sub_cancel]

variable {n : ℕ}

/-- The times hitting any open target are available after arbitrarily small
perturbations of all the angles. -/
theorem dense_hitting_angles (d : Fin n → ℤ) (hd : ∀ i, d i ≠ 0)
    (U : Set (rotations × (Fin n → UnitAddCircle))) (hu : IsOpen U) (hne : U.Nonempty) :
    Dense (⋃ k : ℤ, (fun θ : Fin n → UnitAddCircle =>
      (rotor ^ k, fun i => k • (d i • θ i))) ⁻¹' U) := by
  obtain ⟨⟨u,y⟩,hy⟩ := hne
  rw [dense_iff_inter_open]
  rintro V hv ⟨x,hx⟩
  choose a ha he using fun i => approximate_angles (x i) (y i) (d i) (hd i)
  have ht : Tendsto (fun k i => a i k) atTop (𝓝 x) := tendsto_pi_nhds.mpr ha
  have hr : MapClusterPt u atTop (fun k : ℕ => rotor ^ k) := by
    rw [mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers]
    change u ∈ ((Subgroup.zpowers rotor).topologicalClosure : Set rotations)
    rw [Subgroup.topologicalClosure_coe, Subgroup.coe_zpowers]
    exact rotor_dense u
  have hf : ∃ᶠ k : ℕ in atTop, (rotor ^ k,y) ∈ U :=
    mapClusterPt_iff_frequently.mp hr ((fun v => (v,y)) ⁻¹' U)
      ((hu.preimage (continuous_id.prodMk continuous_const)).mem_nhds hy)
  obtain ⟨k, hk, hk', hkV⟩ := (hf.and_eventually
    ((eventually_gt_atTop 0).and (ht.eventually (hv.eventually_mem hx)))).exists
  refine ⟨fun i => a i k, hkV, mem_iUnion.mpr ⟨(k : ℤ), ?_⟩⟩
  change (rotor ^ (k : ℤ), fun i => (k : ℤ) • (d i • a i k)) ∈ U
  rw [zpow_natCast, show (fun i => (k : ℤ) • (d i • a i k)) = y from
    funext fun i => he i k hk']
  exact hk

theorem exists_dense_angles (d : Fin n → ℤ) (hd : ∀ i, d i ≠ 0) :
    ∃ θ : Fin n → UnitAddCircle,
      DenseRange (fun k : ℤ => (rotor ^ k, fun i => k • (d i • θ i))) := by
  let X := rotations × (Fin n → UnitAddCircle)
  let S := {U ∈ countableBasis X | U.Nonempty}
  let hit (U : Set X) := ⋃ k : ℤ, (fun θ : Fin n → UnitAddCircle =>
    (rotor ^ k, fun i => k • (d i • θ i))) ⁻¹' U
  have hc : S.Countable := (countable_countableBasis X).mono (fun _ h => h.1)
  have ho : ∀ U ∈ S, IsOpen (hit U) := by
    intro U hu
    apply isOpen_iUnion
    intro k
    exact ((isBasis_countableBasis X).isOpen hu.1).preimage
      (continuous_const.prodMk (continuous_pi fun i =>
        ((continuous_apply i).zsmul (d i)).zsmul k))
  have hs : Dense (⋂ U ∈ S, hit U) :=
    dense_biInter_of_isOpen ho hc fun U hu =>
      dense_hitting_angles d hd U ((isBasis_countableBasis X).isOpen hu.1) hu.2
  obtain ⟨θ,hθ⟩ := hs.nonempty
  refine ⟨θ, (isBasis_countableBasis X).dense_iff.mpr (fun U hu hn => ?_)⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter₂.mp hθ U ⟨hu,hn⟩)
  exact ⟨_,hk,k,rfl⟩

theorem dense_single_angle {θ : Fin n → UnitAddCircle} {d : Fin n → ℤ}
    (h : DenseRange (fun k : ℤ => (rotor ^ k, fun i => k • (d i • θ i)))) (i : Fin n) :
    DenseRange (fun k : ℕ => k • θ i) := by
  apply denseRange_zsmul_iff_nsmul.mp
  let f := fun p : rotations × (Fin n → UnitAddCircle) => p.2 i
  have hf : Function.Surjective f := fun y => ⟨(1,fun _ => y), rfl⟩
  have hD := hf.denseRange.comp h ((continuous_apply i).comp continuous_snd)
  apply Dense.mono _ hD
  rintro _ ⟨k,rfl⟩
  exact ⟨k * d i, mul_smul _ _ _⟩

theorem dense_rotation_ergodic {θ : Fin n → UnitAddCircle} {d : Fin n → ℤ}
    (h : DenseRange (fun k : ℤ => (rotor ^ k, fun i => k • (d i • θ i)))) :
    Ergodic (fun p : rotations × (Fin n → UnitAddCircle) =>
      (rotor * p.1, fun i => d i • θ i + p.2 i))
      (rotationLaw.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle)))) := by
  letI : MeasurableSpace (Additive rotations) := rotationsMeasurableSpace
  letI : BorelSpace (Additive rotations) := ⟨rfl⟩
  letI : SecondCountableTopology (Additive rotations) := secondCountable_rotations
  letI : T2Space (Additive rotations) := inferInstanceAs (T2Space rotations)
  letI : CompactSpace (Additive rotations) := rotationsCompact
  let μ : Measure (Additive rotations) := rotationLaw
  let ν := Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))
  haveI : ν.IsAddLeftInvariant := by unfold ν; infer_instance
  haveI : IsFiniteMeasure ν := by unfold ν; infer_instance
  haveI : MeasurableAdd (Additive rotations) :=
    ⟨fun _ => (continuous_const.add continuous_id).measurable,
      fun _ => (continuous_id.add continuous_const).measurable⟩
  haveI : IsProbabilityMeasure μ := rotationLaw_probability
  haveI : μ.IsAddLeftInvariant := ⟨fun x => map_mul_left_eq_self rotationLaw x.toMul⟩
  let g : Additive rotations × (Fin n → UnitAddCircle) :=
    (Additive.ofMul rotor, fun i => d i • θ i)
  have hg : DenseRange (fun k : ℤ => k • g) := h
  haveI : IsFiniteMeasure (μ.prod ν) := by infer_instance
  haveI : (μ.prod ν).IsAddLeftInvariant := by infer_instance
  haveI : (μ.prod ν).InnerRegular := Measure.instInnerRegularOfIsAddHaarMeasureOfCompactSpace _
  exact ergodic_add_left_of_denseRange_zsmul hg (μ.prod ν)

/-- Jointly ergodic circle and compact rotations with all one-coordinate
forward orbits dense. -/
theorem exists_ergodic_angles (d : Fin n → ℤ) (hd : ∀ i, d i ≠ 0) :
    ∃ θ : Fin n → UnitAddCircle, (∀ i, DenseRange (fun k : ℕ => k • θ i)) ∧
      Ergodic (fun p : rotations × (Fin n → UnitAddCircle) =>
        (rotor * p.1, fun i => d i • θ i + p.2 i))
        (rotationLaw.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle)))) := by
  obtain ⟨θ,h⟩ := exists_dense_angles d hd
  exact ⟨θ,dense_single_angle h,dense_rotation_ergodic h⟩

end BinaryShift
