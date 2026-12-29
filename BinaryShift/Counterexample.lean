module

public import BinaryShift.Theorem2
public import BinaryShift.AmbientLaw

@[expose] public section


/-! The answer to the unrestricted split-torus question of §1, stated
directly for a probability on the full S-arithmetic quotient. -/

namespace BinaryShift
open MeasureTheory Entropy Cycle
universe u

/-- An ergodic, compactly supported, nonhomogeneous probability on the
quotient, with zero entropy and trivial lower-rank factors. -/
theorem counterexample (r : ℕ) :
    (∃ F : X r → ℝ, Geometry r F) ∧
    ∃ ν : Measure (X r), IsProbabilityMeasure ν ∧
      IsCompact ν.support ∧ ν.support ⊆ carrierSet (r+3) ∧
      (∀ a : Parameters r, MeasurePreserving (fun x => acting r a • x) ν ν) ∧
      (∀ S : Set (X r), MeasurableSet S →
        (∀ a : Parameters r, (fun x => acting r a • x) ⁻¹' S = S) →
        ν S = 0 ∨ ν Sᶜ = 0) ∧
      (∀ a : Parameters r, ks ν (fun x => acting r a • x) = 0) ∧
      ¬IsHomogeneous ν ∧ ¬IsAlmostHomogeneous ν ∧
      (∀ ρ : Measure (X r), IsProbabilityMeasure ρ → IsAlmostHomogeneous ρ → ν ⟂ₘ ρ) ∧
      (∀ M : RationalGroup (Idx (r+3)), M.Proper → ∀ g h : G r,
        ν (rationalTranslate M g h) = 0) ∧
      ∀ (A : Subgroup (Parameters r)) [A.FiniteIndex] (L : Subgroup (G r)),
        IsClosed (L : Set (G r)) → ∀ (hA : ∀ a ∈ A, acting r a ∈ L) (g : G r),
          0 < ν (orbit L g) →
          ν (orbit L g) = 1 ∧ carrierSet (r+3) ⊆ orbit L g ∧ Invisible.{u} A L hA g := by
  obtain ⟨hg,_,η,hη,_,ha,h,_,hz,_⟩ := theorem2.{u} r
  let μ := realization r η
  haveI : IsProbabilityMeasure (ambientLaw μ) := h.ambient_probability
  refine ⟨hg, ambientLaw μ, inferInstance, ambientLaw_compact_support μ,
    ambientLaw_support_subset μ, h.ambient_invariant, fun _ => h.ambient_ergodic,
    ?_, ?_, h.not_almostHomogeneous, h.obstruction.singular, h.ambient_algebraic, ?_⟩
  · intro a
    have hp : MeasurePreserving (Subtype.val : K r → X r) μ (ambientLaw μ) :=
      ⟨continuous_subtypeVal.measurable, rfl⟩
    exact le_zero_iff.mp ((ks_factor hp (h.ambient_invariant a).measurable
      (translate_val a)).trans_eq (hz a))
  · intro hhom
    have hs : ambientLaw μ ⟂ₘ ambientLaw μ := by
      change ambientLaw (realization r η) ⟂ₘ ambientLaw μ
      conv_lhs => rw [ambient_realization]
      exact mutuallySingular_homogeneous (circleFamily_atomless (r := r) ha 0) hhom
    have hzero := (Measure.MutuallySingular.self_iff _).mp hs
    have hm : ambientLaw μ (carrierSet (r+3)) = 1 := h.ambient_carrier
    simp [hzero] at hm
  · intro A _ L hc hA g hp
    obtain ⟨hsub,hi⟩ := h.ambient_orbit_and_factor A L hc hA g hp
    refine ⟨le_antisymm prob_le_one ?_, hsub, hi⟩
    exact h.ambient_carrier.symm.trans_le (measure_mono hsub)

end BinaryShift
