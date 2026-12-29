module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
A finite partition of a product with a compact group admits approximations by
two fixed finite observations, uniformly over translations in the group variable.
This allows one to encode long orbit segments with just one observation of the
group variable.
-/

noncomputable section
namespace BinaryShift.Entropy
open MeasureTheory Set Topology Filter
open scoped Classical

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem label_cores {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (ρ : Measure Z) [ρ.WeaklyRegular] [IsFiniteMeasure ρ]
    (f : Z → α) (hf : Measurable f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : α → Set Z, (∀ a, K a ⊆ f ⁻¹' {a}) ∧ (∀ a, IsClosed (K a)) ∧
      ρ ((⋃ a, K a)ᶜ) < ENNReal.ofReal δ := by
  let ε := δ / ((Fintype.card α : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  choose K hsub hcl hsmall using fun a : α =>
    (hf (measurableSet_singleton a)).exists_isClosed_sdiff_lt
      (measure_ne_top ρ _) (ENNReal.ofReal_pos.mpr he).ne'
  refine ⟨K, hsub, hcl, ?_⟩
  calc
    ρ ((⋃ a, K a)ᶜ) ≤ ρ (⋃ a, ((f ⁻¹' {a}) \ K a)) :=
      measure_mono fun x hx => mem_iUnion.mpr ⟨f x, rfl, fun h => hx (mem_iUnion.mpr ⟨_, h⟩)⟩
    _ ≤ ∑ a, ρ ((f ⁻¹' {a}) \ K a) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : α, ENNReal.ofReal ε := Finset.sum_le_sum fun a _ => (hsmall a).le
    _ < ENNReal.ofReal δ := by
      rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      apply (ENNReal.ofReal_lt_ofReal_iff hδ).mpr
      unfold ε
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def rot [Group Y] (y : Y) (z : X × Y) := (z.1, y * z.2)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem separate_labels [Group Y] [IsTopologicalGroup Y] [CompactSpace Y]
    (f : X × Y → α) (K : α → Set (X × Y)) (hsub : ∀ a, K a ⊆ f ⁻¹' {a})
    (hcl : ∀ a, IsClosed (K a)) :
    ∃ U : Set ((X × Y) × (X × Y)), IsOpen U ∧ (∀ z, (z,z) ∈ U) ∧
      ∀ z z', (z,z') ∈ U → ∀ y : Y,
        rot y z ∈ ⋃ a, K a → rot y z' ∈ ⋃ a, K a → f (rot y z) = f (rot y z') := by
  let D : Set (((X × Y) × (X × Y)) × Y) :=
    ⋃ a, ⋃ b, {x | a ≠ b ∧ rot x.2 x.1.1 ∈ K a ∧ rot x.2 x.1.2 ∈ K b}
  have hD : IsClosed D := by
    refine isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b => ?_
    by_cases h : a = b
    · simp [h]
    simp only [ne_eq, h, not_false_eq_true, true_and]
    exact ((hcl a).preimage
      (continuous_fst.fst.fst.prodMk (continuous_snd.mul continuous_fst.fst.snd))).inter
      ((hcl b).preimage
        (continuous_fst.snd.fst.prodMk (continuous_snd.mul continuous_fst.snd.snd)))
  refine ⟨(Prod.fst '' D)ᶜ, (isClosedMap_fst_of_compactSpace _ hD).isOpen_compl, ?_, ?_⟩
  · intro z
    rintro ⟨⟨p,y⟩,hd,hp⟩
    change p = (z,z) at hp
    subst p
    obtain ⟨a,b,hne,ha,hb⟩ := mem_iUnion₂.mp hd
    exact hne ((show f (rot y z) = a from hsub a ha).symm.trans (hsub b hb))
  · intro z z' hu y hz hz'
    obtain ⟨a,ha⟩ := mem_iUnion.mp hz
    obtain ⟨b,hb⟩ := mem_iUnion.mp hz'
    by_contra h
    have hne : a ≠ b := fun he =>
      h ((show f (rot y z) = a from hsub a ha).trans
        (he.trans (show f (rot y z') = b from hsub b hb).symm))
    exact hu ⟨((z,z'),y),mem_iUnion₂.mpr ⟨a,b,hne,ha,hb⟩,rfl⟩

private theorem finite_rectangle_codes [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    (U : Set ((X × Y) × (X × Y))) (ho : IsOpen U) (hd : ∀ z, (z,z) ∈ U) :
    ∃ n : ℕ, ∃ (p : X → (Fin n → Bool)) (q : Y → (Fin n → Bool)),
      Measurable p ∧ Measurable q ∧ ∀ z z' : X × Y,
        p z.1 = p z'.1 → q z.2 = q z'.2 → (z,z') ∈ U := by
  have localV (z : X × Y) :
      ∃ (A : Set X) (B : Set Y), IsOpen A ∧ IsOpen B ∧ z.1 ∈ A ∧ z.2 ∈ B ∧
        (A ×ˢ B) ×ˢ (A ×ˢ B) ⊆ U := by
    obtain ⟨W,W',hW,hz,hW',hz', hWW'⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds (hd z))
    obtain ⟨A,B,hA,ha,hB,hb,hsub⟩ := mem_nhds_prod_iff'.mp
      ((hW.inter hW').mem_nhds (show (z.1,z.2) ∈ W ∩ W' from ⟨hz,hz'⟩))
    exact ⟨A,B,hA,hB,ha,hb, fun _ ht => hWW' ⟨(hsub ht.1).1, (hsub ht.2).2⟩⟩
  choose A B ha hb hx hy hu using localV
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun z => A z ×ˢ B z)
    (fun z => (ha z).prod (hb z)) (fun z _ => mem_iUnion.mpr ⟨z,hx z,hy z⟩)
  let e := Fintype.equivFin (↥t)
  let p (x : X) (i : Fin (Fintype.card (↥t))) := if x ∈ A (e.symm i).val then true else false
  let q (y : Y) (i : Fin (Fintype.card (↥t))) := if y ∈ B (e.symm i).val then true else false
  refine ⟨_, p, q, ?_, ?_, ?_⟩
  · exact Measurable.of_eval fun i =>
      Measurable.ite (ha _).measurableSet measurable_const measurable_const
  · exact Measurable.of_eval fun i =>
      Measurable.ite (hb _).measurableSet measurable_const measurable_const
  · intro z z' h₁ h₂
    obtain ⟨k,hk,hzk⟩ := mem_iUnion₂.mp (ht (mem_univ z))
    have hp := congrFun h₁ (e ⟨k,hk⟩)
    have hq := congrFun h₂ (e ⟨k,hk⟩)
    simp [p,hzk.1] at hp
    simp [q,hzk.2] at hq
    exact hu k ⟨hzk,hp,hq⟩

/-- Two fixed finite observations suffice to approximate all left translates
of a finite-valued measurable observable. The decoder may depend on the translate. -/
theorem uniform_approx [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [Group Y] [IsTopologicalGroup Y] [T2Space Y] [CompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (f : X × Y → α) (hf : Measurable f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ (p : X → (Fin n → Bool)) (q : Y → (Fin n → Bool)),
      Measurable p ∧ Measurable q ∧ ∀ y : Y, ∃ d : (Fin n → Bool) × (Fin n → Bool) → α,
        (μ.prod ν).real {z | f (z.1, y * z.2) ≠ d (p z.1, q z.2)} < δ := by
  obtain ⟨K,hsub,hcl,hsmall⟩ := label_cores (μ.prod ν) f hf δ hδ
  obtain ⟨U,ho,hdiag,hsep⟩ := separate_labels f K hsub hcl
  obtain ⟨n,p,q,hp,hq,hcodes⟩ := finite_rectangle_codes U ho hdiag
  obtain ⟨z₀,_⟩ := nonempty_of_measure_ne_zero (show (μ.prod ν) Set.univ ≠ 0 by simp)
  refine ⟨n,p,q,hp,hq,?_⟩
  intro y
  have ex (t : (Fin n → Bool) × (Fin n → Bool)) :
      ∃ a : α, ∀ z : X × Y, (p z.1,q z.2) = t → rot y z ∈ ⋃ i, K i → f (rot y z) = a := by
    by_cases h : ∃ z : X × Y, (p z.1,q z.2) = t ∧ rot y z ∈ ⋃ i, K i
    · obtain ⟨z,hz,hk⟩ := h
      refine ⟨f (rot y z), ?_⟩
      intro z' hz' hk'
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hz'.trans hz.symm)
      exact hsep z' z (hcodes _ _ h₁ h₂) y hk' hk
    · exact ⟨f z₀, fun z hz hk => (h ⟨z,hz,hk⟩).elim⟩
  choose d hd using ex
  refine ⟨d, ?_⟩
  apply ENNReal.toReal_lt_of_lt_ofReal
  have hr : MeasurePreserving (rot y) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_mul_left ν y)
  have hm : MeasurableSet (⋃ i, K i) := MeasurableSet.iUnion fun i => (hcl i).measurableSet
  refine lt_of_le_of_lt (measure_mono (t := rot y ⁻¹' (⋃ i,K i)ᶜ) ?_) ?_
  · exact fun z hz hk => hz (hd _ z rfl hk)
  · rwa [hr.measure_preimage hm.compl.nullMeasurableSet]

end BinaryShift.Entropy
