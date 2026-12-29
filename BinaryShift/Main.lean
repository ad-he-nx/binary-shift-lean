module

public import BinaryShift.Almost
public import BinaryShift.AtomCover
public import BinaryShift.RationalLaw
public import BinaryShift.Smooth
public import BinaryShift.Zero

@[expose] public section


/-!
# Counterexamples to a conjecture of Einsiedler and Lindenstrauss

Theorem 2, parts (i)–(iii).
The parameter r counts the directions *after* the first two. Thus
R = r+2 is the rank and the dimension is 2(r+3) = 2R+2.
All the objects (the group, the compact carrier, its dynamics and the
probability law) are the explicit constructions of Sections 2.1–2.2.
-/
noncomputable section
namespace BinaryShift
open Cycle MeasureTheory Entropy
universe u

abbrev G (r : ℕ) := Ambient (Idx (r+3))
abbrev X (r : ℕ) := Space (Idx (r+3))

instance quotientMeasurableSpace (r : ℕ) : MeasurableSpace (X r) := borel (X r)
instance quotientBorelSpace (r : ℕ) : BorelSpace (X r) := ⟨rfl⟩

variable {r : ℕ}

/-- The probability on K viewed as a measure on the ambient quotient. -/
def ambientLaw (ν : Measure (K r)) : Measure (X r) := ν.map Subtype.val

/-- The extension of a given binary process, supported on K. -/
def realization (r : ℕ) (η : Measure Bits) : Measure (K r) :=
  carrierLaw rotationLaw (circleFamily r η)

instance realization_probability (r : ℕ) (η : Measure Bits) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (realization r η) := by unfold realization; infer_instance

theorem ambient_realization (η : Measure Bits) :
    ambientLaw (realization r η) = (rotationLaw.prod (Measure.pi (circleFamily r η))).map phi := by
  rw [ambientLaw, realization, carrierLaw, Measure.map_map continuous_subtypeVal.measurable
    parametrization.continuous.measurable]
  rfl

/-- The orbit and factor conclusion, and the two singularity conclusions.
The homomorphism in Invisible may take values in *any* first-countable
Hausdorff topological group. -/
structure Obstruction (ν : Measure (K r)) : Prop where
  orbit_and_factor :
    ∀ (A : Subgroup (Parameters r)) [A.FiniteIndex] (L : Subgroup (G r)),
      IsClosed (L : Set (G r)) → ∀ (hA : ∀ a ∈ A, acting r a ∈ L) (g : G r),
        0 < ν {x | x.val ∈ orbit L g} →
        carrierSet (r+3) ⊆ orbit L g ∧ Invisible.{u} A L hA g
  algebraic :
    ∀ M : RationalGroup (Idx (r+3)), M.Proper → ∀ g h : G r,
      ν {x | x.val ∈ rationalTranslate M g h} = 0
  singular :
    ∀ ρ : Measure (X r), IsProbabilityMeasure ρ → IsAlmostHomogeneous ρ →
      ambientLaw ν ⟂ₘ ρ

theorem obstruction_of_ac {η : Measure Bits} [IsProbabilityMeasure η]
    (ht : MeasurePreserving (shift 1) η η) (ha : AtomlessFuture η)
    {ν : Measure (K r)} (hν : ν ≪ realization r η) : Obstruction.{u} ν := by
  have inv := circleFamily_stationary (r := r) ht
  have atom := circleFamily_atomless (r := r) ha
  refine ⟨fun A _ L hc hA g hp => finite_index_obstruction inv atom hν A L hc hA g hp,
    fun _ hM g h => ac_rationalTranslate_null (by omega) inv atom hν hM g h, ?_⟩
  intro ρ hp hh
  have hmap : ambientLaw ν ≪ ambientLaw (realization r η) :=
    hν.map continuous_subtypeVal.measurable
  rw [ambient_realization] at hmap
  exact (mutuallySingular_almost (atom 0) hh).mono_ac hmap (Measure.AbsolutelyContinuous.refl _)

/-- The dynamical assertions for a prescribed input law and its extension. -/
structure Realizes (η : Measure Bits) (μ : Measure (K r)) : Prop where
  probability : IsProbabilityMeasure μ
  ergodic : JointlyErgodic μ
  factor_law : MeasurePreserving readShift μ η
  entropy : ∀ a : Parameters r,
    ks μ (translate a) = (a.toAdd 0).natAbs * ks η (shift 1)
  obstruction : Obstruction.{u} μ
  persists : ∀ ν : Measure (K r), ν ≪ μ → Obstruction.{u} ν
  components : ∀ A : Subgroup (Parameters r), A.FiniteIndex →
    (∃ S, InvariantAtom μ A S ∧ (∀ a, InvariantAtom μ A (translate a ⁻¹' S)) ∧
      μ (⋃ q : Parameters r ⧸ A, translate q.out ⁻¹' S)ᶜ = 0) ∧
    ∀ S, InvariantAtom μ A S → IsProbabilityMeasure (component μ S) ∧
      (∀ a ∈ A, MeasurePreserving (translate a) (component μ S) (component μ S)) ∧
      (∀ T, MeasurableSet T → Stable A T →
        component μ S T = 0 ∨ component μ S Tᶜ = 0) ∧ Obstruction.{u} (component μ S)

theorem realizes_process (r : ℕ) {η : Measure Bits} [IsProbabilityMeasure η]
    (ht : Ergodic (shift 1) η) (ha : AtomlessFuture η) :
    Realizes.{u} η (realization r η) := by
  have hi := ht.toMeasurePreserving
  have he : JointlyErgodic (realization r η) :=
    ⟨circle_invariant hi, fun _ => circle_carrier_ergodic ht⟩
  refine ⟨inferInstance, he, circle_readShift r, directional_entropy hi,
    obstruction_of_ac hi ha (Measure.AbsolutelyContinuous.refl _),
    fun _ h => obstruction_of_ac hi ha h, ?_⟩
  intro A hfin
  refine ⟨full_component_cover he A, ?_⟩
  intro S hs
  obtain ⟨h₁,h₂,h₃⟩ := component_ergodic he hs
  exact ⟨h₁,h₂,h₃,obstruction_of_ac hi ha component_ac⟩

end BinaryShift
