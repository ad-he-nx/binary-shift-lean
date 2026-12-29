module

public import BinaryShift.Conclusion
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section


/-!
The realization as a probability on the full homogeneous quotient.
The inclusion of the carrier intertwines the action with left translation.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set
universe u

variable {r : ℕ} {η : Measure Bits} {μ : Measure (K r)}

/-- Even for a nonmeasurable target, the ambient mass is its mass on the carrier. -/
theorem ambientLaw_apply (μ : Measure (K r)) (S : Set (X r)) :
    ambientLaw μ S = μ (Subtype.val ⁻¹' S) :=
  compact_carrier.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding.map_apply _ _

theorem ambientLaw_carrier_compl (μ : Measure (K r)) :
    ambientLaw μ (carrierSet (r+3))ᶜ = 0 := by
  rw [ambientLaw_apply]
  have he : (Subtype.val : K r → X r) ⁻¹' (carrierSet (r+3))ᶜ = ∅ :=
    eq_empty_of_forall_notMem fun x h => h x.property
  rw [he, measure_empty]

theorem ambientLaw_support_subset (μ : Measure (K r)) :
    (ambientLaw μ).support ⊆ carrierSet (r+3) :=
  Measure.support_subset_of_isClosed compact_carrier.isClosed (ambientLaw_carrier_compl μ)

theorem ambientLaw_compact_support (μ : Measure (K r)) :
    IsCompact (ambientLaw μ).support :=
  compact_carrier.of_isClosed_subset Measure.isClosed_support (ambientLaw_support_subset μ)

/-- Pushing to the quotient preserves the entire topological support. -/
theorem ambientLaw_support (μ : Measure (K r)) :
    (ambientLaw μ).support = Subtype.val '' μ.support := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨⟨x,ambientLaw_support_subset μ hx⟩, ?_, rfl⟩
    rw [Measure.support_eq_forall_isOpen] at hx ⊢
    intro V hv ho
    obtain ⟨U,hu,rfl⟩ := isOpen_induced_iff.mp ho
    rw [← ambientLaw_apply]
    exact hx U hv hu
  · rintro _ ⟨x,hx,rfl⟩
    rw [Measure.support_eq_forall_isOpen] at hx ⊢
    intro U hu ho
    rw [ambientLaw_apply]
    exact hx _ hu (ho.preimage continuous_subtypeVal)

theorem Realizes.ambient_probability (h : Realizes.{u} η μ) :
    IsProbabilityMeasure (ambientLaw μ) := by
  haveI := h.probability
  unfold ambientLaw; infer_instance

theorem Realizes.ambient_carrier (h : Realizes.{u} η μ) :
    ambientLaw μ (carrierSet (r+3)) = 1 := by
  haveI := h.ambient_probability
  have he := measure_add_measure_compl (μ := ambientLaw μ) compact_carrier.measurableSet
  rwa [ambientLaw_carrier_compl, add_zero, measure_univ] at he

theorem Realizes.ambient_invariant (h : Realizes.{u} η μ) (a : Parameters r) :
    MeasurePreserving (fun x : X r => acting r a • x) (ambientLaw μ) (ambientLaw μ) := by
  have hm : Measurable (fun x : X r => acting r a • x) := (continuous_const_smul _).measurable
  have he : (fun x : X r => acting r a • x) ∘ (Subtype.val : K r → X r) =
      Subtype.val ∘ translate a := funext fun x => (translate_val a x).symm
  refine ⟨hm, ?_⟩
  rw [ambientLaw, Measure.map_map hm continuous_subtypeVal.measurable, he,
    ← Measure.map_map continuous_subtypeVal.measurable (h.ergodic.1 a).measurable,
    (h.ergodic.1 a).map_eq]

theorem Realizes.ambient_ergodic (h : Realizes.{u} η μ) {S : Set (X r)}
    (hm : MeasurableSet S) (hi : ∀ a : Parameters r, (fun x => acting r a • x) ⁻¹' S = S) :
    ambientLaw μ S = 0 ∨ ambientLaw μ Sᶜ = 0 := by
  rw [ambientLaw_apply, ambientLaw_apply, preimage_compl]
  apply h.ergodic.2 _ (continuous_subtypeVal.measurable hm)
  intro a
  calc
    _ = Subtype.val ⁻¹' ((fun x => acting r a • x) ⁻¹' S) := by
      ext x
      simp only [mem_preimage, translate_val]
    _ = _ := by rw [hi a]

theorem Realizes.not_almostHomogeneous (h : Realizes.{u} η μ) :
    ¬IsAlmostHomogeneous (ambientLaw μ) := by
  intro hh
  have hz := (Measure.MutuallySingular.self_iff _).mp
    (h.obstruction.singular _ h.ambient_probability hh)
  have he := h.ambient_carrier
  simp [hz] at he

/-- The factor obstruction expressed using ambient orbit mass. -/
theorem Realizes.ambient_orbit_and_factor (h : Realizes.{u} η μ)
    (A : Subgroup (Parameters r)) [A.FiniteIndex] (L : Subgroup (G r))
    (hc : IsClosed (L : Set (G r))) (hA : ∀ a ∈ A, acting r a ∈ L) (g : G r)
    (hp : 0 < ambientLaw μ (orbit L g)) :
    carrierSet (r+3) ⊆ orbit L g ∧ Invisible.{u} A L hA g := by
  rw [ambientLaw_apply] at hp
  exact h.obstruction.orbit_and_factor A L hc hA g hp

theorem Realizes.ambient_algebraic (h : Realizes.{u} η μ)
    (M : RationalGroup (Cycle.Idx (r+3))) (hM : M.Proper) (g k : G r) :
    ambientLaw μ (rationalTranslate M g k) = 0 := by
  rw [ambientLaw_apply]
  exact h.obstruction.algebraic M hM g k

end BinaryShift
