module

public import BinaryShift.Conclusion

@[expose] public section


/-!
# Finite ergodic decomposition after a finite-index restriction

We order the coset translates of an invariant atom. From each translate
we remove the preceding ones and discard pieces of zero mass. The remaining
pieces are disjoint invariant atoms of equal mass. Their normalized
restrictions give a finite convex decomposition of the original probability.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set Function
open scoped ENNReal
universe u

variable {r : ℕ} {μ : Measure (K r)} {A : Subgroup (Parameters r)}

/-- A finite convex decomposition into pairwise disjoint invariant atoms
and their ergodic component probabilities, each retaining the conclusions
of Theorem 2(ii) and (iii), also for further finite-index restrictions. -/
def FiniteErgodicDecomposition (μ : Measure (K r)) (A : Subgroup (Parameters r)) : Prop :=
  ∃ (n : ℕ) (S : Fin n → Set (K r)), 0 < n ∧ n ≤ A.index ∧
    Pairwise (Disjoint on S) ∧ μ (⋃ i, S i)ᶜ = 0 ∧
    (∀ i, InvariantAtom μ A (S i)) ∧ (∀ i j, μ (S i) = μ (S j)) ∧
    (∑ i, μ (S i)) = 1 ∧ μ = ∑ i, μ (S i) • component μ (S i) ∧
    ∀ i, IsProbabilityMeasure (component μ (S i)) ∧
      (∀ a ∈ A, MeasurePreserving (translate a) (component μ (S i)) (component μ (S i))) ∧
      (∀ T, MeasurableSet T → Stable A T →
        component μ (S i) T = 0 ∨ component μ (S i) Tᶜ = 0) ∧
      Obstruction.{u} (component μ (S i))

/-- A positive invariant part of an atom has its full mass and is itself
an atom. This also handles two translates which coincide only modulo null sets. -/
private theorem atom_subset {U V : Set (K r)} (hat : InvariantAtom μ A V)
    (hu : U ⊆ V) (hm : MeasurableSet U) (hs : Stable A U) (hp : 0 < μ U) :
    InvariantAtom μ A U ∧ μ U = μ V := by
  refine ⟨⟨hm,hs,hp,fun T ht hi => ?_⟩, ?_⟩
  · exact (hat.2.2.2 T ht hi).imp
      (measure_mono_null (inter_subset_inter hu Subset.rfl))
      (measure_mono_null (inter_subset_inter hu Subset.rfl))
  · have hi : V ∩ U = U := inter_eq_self_of_subset_right hu
    have hz : μ (V \ U) = 0 :=
      (hat.2.2.2 U hm hs).resolve_left (by rw [hi]; exact hp.ne')
    have he : μ (V ∩ U) + μ (V \ U) = μ V := measure_inter_add_diff V hm
    rwa [hi,hz,add_zero] at he

private theorem partition_atoms [IsProbabilityMeasure μ] {m : ℕ} (V : Fin m → Set (K r))
    (hat : ∀ i, InvariantAtom μ A (V i)) (he : ∀ i j, μ (V i) = μ (V j))
    (hc : μ (⋃ i, V i)ᶜ = 0) :
    ∃ (n : ℕ) (S : Fin n → Set (K r)), 0 < n ∧ n ≤ m ∧
      Pairwise (Disjoint on S) ∧ μ (⋃ i, S i)ᶜ = 0 ∧
      (∀ i, InvariantAtom μ A (S i)) ∧ (∀ i j, μ (S i) = μ (S j)) := by
  classical
  let D := disjointed V
  have hd (i) : MeasurableSet (D i) ∧ Stable A (D i) := by
    refine disjointedRec (p := fun U => MeasurableSet U ∧ Stable A U)
      (f := V) ?_ ⟨(hat i).1, (hat i).2.1⟩
    rintro U j ⟨hu,hs⟩
    refine ⟨hu.diff (hat j).1, fun a ha => ?_⟩
    rw [preimage_diff, hs a ha, (hat j).2.1 a ha]
  have hD : ∀ᵐ x ∂μ, x ∈ ⋃ i, D i := by
    rw [show (⋃ i, D i) = ⋃ i, V i from iUnion_disjointed]
    exact hc
  have hpos : ∀ᵐ x ∂μ, ∀ i, x ∈ D i → 0 < μ (D i) := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hz : μ (D i) = 0
    · have hnot : ∀ᵐ x ∂μ, x ∉ D i := by rw [ae_iff]; simpa using hz
      exact hnot.mono fun _ hx h => False.elim (hx h)
    · exact Filter.Eventually.of_forall fun _ _ => pos_iff_ne_zero.mpr hz
  let I := {i : Fin m // 0 < μ (D i)}
  have hcov : ∀ᵐ x ∂μ, x ∈ ⋃ i : I, D i.val := by
    filter_upwards [hD, hpos] with x hx hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i,hp i hi⟩,hi⟩
  have hI : Nonempty I := by
    obtain ⟨x,hx⟩ := hcov.exists
    exact (mem_iUnion.mp hx).nonempty
  let e := (Fintype.equivFin I).symm
  have ha (i : I) := atom_subset (hat i.val) (disjointed_subset V i.val)
    (hd i.val).1 (hd i.val).2 i.property
  refine ⟨Fintype.card I, fun i => D (e i).val, Fintype.card_pos, ?_, ?_, ?_,
    fun i => (ha (e i)).1, fun i j => ?_⟩
  · exact (Fintype.card_subtype_le _).trans (Fintype.card_fin m).le
  · intro i j hij
    exact disjoint_disjointed V (Subtype.val_injective.ne (e.injective.ne hij))
  · rw [e.surjective.iUnion_comp (fun i : I => D i.val)]
    exact hcov
  · exact (ha (e i)).2.trans ((he _ _).trans (ha (e j)).2.symm)

/-- The probability in the construction is a finite uniform mixture of
the ergodic components of every finite-index restriction. -/
theorem Realizes.finite_decomposition {η : Measure Bits} (h : Realizes.{u} η μ)
    (A : Subgroup (Parameters r)) [hf : A.FiniteIndex] :
    FiniteErgodicDecomposition.{u} μ A := by
  letI := h.probability
  letI := Fintype.ofFinite (Parameters r ⧸ A)
  obtain ⟨⟨U,hu,htr,hcov⟩,hcomp⟩ := h.components A hf
  let e : Fin A.index ≃ (Parameters r ⧸ A) := (Fintype.equivFinOfCardEq
    (by rw [A.index_eq_card, Nat.card_eq_fintype_card])).symm
  let V (i) := translate (e i).out ⁻¹' U
  have hm (i) : μ (V i) = μ U :=
    (h.ergodic.1 _).measure_preimage hu.1.nullMeasurableSet
  have hc : μ (⋃ i, V i)ᶜ = 0 := by
    rw [show (⋃ i, V i) = ⋃ q : Parameters r ⧸ A, translate q.out ⁻¹' U from
      e.surjective.iUnion_comp (fun q => translate q.out ⁻¹' U)]
    exact hcov
  obtain ⟨n,S,hp,hle,hd,hc,hat,he⟩ := partition_atoms V (fun _ => htr _)
    (fun i j => (hm i).trans (hm j).symm) hc
  refine ⟨n,S,hp,hle,hd,hc,hat,he,?_,?_,fun i => hcomp _ (hat i)⟩
  · have hw := measure_add_measure_compl (μ := μ) (MeasurableSet.iUnion fun i => (hat i).1)
    rwa [hc, add_zero, measure_univ, measure_iUnion hd (fun i => (hat i).1), tsum_fintype] at hw
  · have hs : μ.restrict (⋃ i, S i) = μ := Measure.restrict_eq_self_of_ae_mem hc
    rw [Measure.restrict_iUnion hd (fun i => (hat i).1), Measure.sum_fintype] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [component, smul_smul, ENNReal.mul_inv_cancel (hat i).2.2.1.ne'
      (measure_ne_top μ _), one_smul]

end BinaryShift
