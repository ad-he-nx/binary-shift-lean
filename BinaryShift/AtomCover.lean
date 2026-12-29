module

public import BinaryShift.Components

@[expose] public section


/-! Every member of the finite coset cover gives an ergodic component. -/

namespace BinaryShift
open MeasureTheory Set

variable {r : ℕ} {μ : Measure (K r)} {A : Subgroup (Parameters r)} {S : Set (K r)}

private theorem stable_translate (hs : Stable A S) (a : Parameters r) :
    Stable A (translate a ⁻¹' S) := by
  intro b hb
  calc
    _ = translate a ⁻¹' (translate b ⁻¹' S) := by
      ext x
      simp only [mem_preimage, ← translate_mul, mul_comm a b]
    _ = _ := by rw [hs b hb]

theorem atom_translate (he : JointlyErgodic μ) (hat : InvariantAtom μ A S) (a : Parameters r) :
    InvariantAtom μ A (translate a ⁻¹' S) := by
  obtain ⟨hm,hs,hp,h⟩ := hat
  refine ⟨(he.1 a).measurable hm, stable_translate hs a,
    (he.1 a).measure_preimage hm.nullMeasurableSet |>.symm ▸ hp, ?_⟩
  intro T ht hsT
  have hm' := (he.1 a⁻¹).measurable ht
  have hcancel : translate a ⁻¹' (translate a⁻¹ ⁻¹' T) = T := by
    ext x
    simp only [mem_preimage, ← translate_mul, inv_mul_cancel, translate_one]
  have h₁ := (he.1 a).measure_preimage (hm.inter hm').nullMeasurableSet
  have h₂ := (he.1 a).measure_preimage (hm.inter hm'.compl).nullMeasurableSet
  rw [preimage_inter, hcancel] at h₁
  rw [preimage_inter, preimage_compl, hcancel] at h₂
  rw [h₁, h₂]
  exact h _ hm' (stable_translate hsT _)

theorem full_component_cover [IsProbabilityMeasure μ] (he : JointlyErgodic μ)
    (A : Subgroup (Parameters r)) [A.FiniteIndex] :
    ∃ T, InvariantAtom μ A T ∧ (∀ a, InvariantAtom μ A (translate a ⁻¹' T)) ∧
      μ (⋃ q : Parameters r ⧸ A, translate q.out ⁻¹' T)ᶜ = 0 := by
  obtain ⟨T,ht,hc⟩ := finite_component_cover he A
  exact ⟨T,ht,atom_translate he ht,hc⟩

end BinaryShift
