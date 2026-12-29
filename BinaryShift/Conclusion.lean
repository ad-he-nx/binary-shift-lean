module

public import BinaryShift.Main
public import BinaryShift.Spectrum

@[expose] public section


/-! The common geometric objects and the zero-entropy example. -/
noncomputable section
namespace BinaryShift
open Cycle MeasureTheory Entropy Set
universe u

variable {r : ℕ}

theorem discrete_lattice (s : ℕ) : DiscreteTopology (lattice (Idx s)) := by
  apply discreteTopology_of_isOpen_singleton_one
  have he : ({1} : Set (lattice (Idx s))) =
      Subtype.val ⁻¹' {g : Ambient (Idx s) | g ∈ lattice (Idx s) ∧ g ≠ 1}ᶜ := by
    ext x
    change x = 1 ↔ ¬(x.val ∈ lattice (Idx s) ∧ x.val ≠ 1)
    constructor
    · rintro rfl ⟨_,h⟩
      exact h rfl
    · intro h
      exact Subtype.ext (Classical.byContradiction fun hn => h ⟨x.property,hn⟩)
  rw [he]
  exact (closed_nonidentity_lattice s).isOpen_compl.preimage continuous_subtypeVal

theorem translate_val (a : Parameters r) (x : K r) :
    (translate a x).val = acting r a • x.val := onCarrier_val _ (weights_zero _) x

theorem invariant_carrier (a : Parameters r) :
    (fun x : X r => acting r a • x) '' carrierSet (r+3) = carrierSet (r+3) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hm := (translate a ⟨y,hy⟩).property
    rw [translate_val] at hm
    exact hm
  · intro hx
    refine ⟨(translate a⁻¹ ⟨x,hx⟩).val, (translate a⁻¹ ⟨x,hx⟩).property, ?_⟩
    dsimp only
    rw [translate_val, map_inv, smul_inv_smul]

/-- All objects here are fixed before the input law is chosen. -/
structure Geometry (r : ℕ) (F : X r → ℝ) : Prop where
  dimension : Fintype.card (Idx (r+3)) = 2 * (r+2) + 2
  discrete_Γ : DiscreteTopology (lattice (Idx (r+3)))
  faithful : Function.Injective (acting r)
  diagonal : ∀ a : Parameters r, ∀ i j, i ≠ j → acting r a i j = 0
  closed : IsClosed ((acting r).range : Set (G r))
  discrete : DiscreteTopology (acting r).range
  compact : IsCompact (carrierSet (r+3))
  invariant : ∀ a : Parameters r, (fun x : X r => acting r a • x) '' carrierSet (r+3) =
    carrierSet (r+3)
  action : ∀ a : Parameters r, ∀ x : K r, (translate a x).val = acting r a • x.val
  continuous : Continuous (readShift (s := r+3))
  onto : Function.Surjective (readShift (s := r+3))
  intertwining : ∀ a : Parameters r, ∀ x : K r,
    readShift (translate a x) = shift (a.toAdd 0) (readShift x)
  smooth : SmoothObservable F
  compact_support : HasCompactSupport F
  digit_zero : ∀ x : K r, F x.val = (digit (readShift x) 0 : ℝ)

theorem geometry (r : ℕ) : ∃ F : X r → ℝ, Geometry r F := by
  obtain ⟨F,hs,hk,hd⟩ := exists_smooth_digit (r+3)
  refine ⟨F, ?_, discrete_lattice _, acting_injective _, acting_diagonal, acting_closed _,
    acting_discrete _, compact_carrier, invariant_carrier, translate_val,
    continuous_readShift, readShift_surjective, readShift_action, hs,hk,hd⟩
  simp [Idx]
  omega

/-- The extension is simultaneously ergodic, spectrally discrete and of
zero entropy in every direction for any dense first circle rotation. -/
theorem zero_example (r : ℕ) {θ : Phase} (hd : DenseRange (fun n : ℕ => n • θ)) :
    Realizes.{u} (circleLaw θ) (realization r (circleLaw θ)) ∧
    DiscreteSpectrum (realization r (circleLaw θ)) translate ∧
    ∀ a : Parameters r, ks (realization r (circleLaw θ)) (translate a) = 0 :=
  ⟨realizes_process r (ergodic_circleLaw_of_dense hd) (circleLaw_atomless hd),
    circleFamily_discreteSpectrum r θ, all_circle_entropy_zero θ⟩

/-- Theorem 2(i)–(iii) and the finite-index clauses, in every rank.
The formula for the measure is part of the conclusion. -/
theorem cycle_construction (r : ℕ) :
    (∃ F : X r → ℝ, Geometry r F) ∧
    ∀ (η : Measure Bits) [IsProbabilityMeasure η],
      Ergodic (shift 1) η → AtomlessFuture η → Realizes.{u} η (realization r η) :=
  ⟨geometry r, fun _ _ ht ha => realizes_process _ ht ha⟩

end BinaryShift
