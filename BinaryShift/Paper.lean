module

public import BinaryShift.PaperAlgebraic
public import BinaryShift.Theorem2
public import BinaryShift.PaperAverage
public import BinaryShift.PaperEntropy
public import BinaryShift.PaperFactors
public import BinaryShift.PaperComponents
public import BinaryShift.PaperCoordinates

@[expose] public section


/-!
# Theorem 2 in the conventions of the preprint

Read `Paper.theorem2` first. The three predicates in this file expand its
quantifiers. The shift, diagonal group, carrier and law are the explicit
constructions from §§2.1–2.2. The integer R in the last statement is the
rank in the article. All matrix indices use zero-based block numbers.
-/

namespace BinaryShift.Paper
open Cycle MeasureTheory Entropy
universe u

variable {r : ℕ} {η : Measure Bits} {μ : Measure (K r)}

/-- Parts (ii) and (iii) apply to the original law and to each component. -/
structure Obstructions (μ : Measure (K r)) : Prop where
  orbit_and_factor :
    ∀ (A₀ : Subgroup (G r)), A₀ ≤ (acting r).range →
    ∀ [(A₀.subgroupOf (acting r).range).FiniteIndex] (L : Subgroup (G r)),
      A₀ ≤ L → IsClosed (L : Set (G r)) → ∀ x : X r,
      0 < ambientLaw μ (MulAction.orbit L x) →
        carrierSet (r+3) ⊆ MulAction.orbit L x ∧
        ∀ (P : Type u) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
          [LocallyCompactSpace P] [SecondCountableTopology P]
          (φ : L →* P), Continuous φ →
          NoDiscreteCopy (r+2) ((A₀.subgroupOf L).map φ) →
          ∀ B : Subgroup P, IsClosed (B : Set P) →
          ∀ hB : (MulAction.stabilizer L x).map φ ≤ B,
            ∃ c : P ⧸ B, ∀ y : MulAction.orbit L x,
              y.val ∈ carrierSet (r+3) → orbitFactor hB y = c
  algebraic :
    ∀ M : RationalGroup (Idx (r+3)), M.points ℂ ≠ ⊤ → ∀ g h : G r,
      ambientLaw μ (algebraicTranslate M g h) = 0
  singular :
    ∀ ν : Measure (X r), IsProbabilityMeasure ν → AlmostHomogeneous ν → ambientLaw μ ⟂ₘ ν

theorem obstructions (h : Obstruction.{u} μ) : Obstructions.{u} μ := by
  refine ⟨?_, ?_, fun _ _ => singular_average h _⟩
  · intro A₀ hA hfin L hL hc x hp
    constructor
    · obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      rw [orbit_mk, ambientLaw_apply] at hp
      rw [orbit_mk]
      haveI := finiteIndex_parameters A₀
      exact (h.orbit_and_factor (A₀.comap (acting r)) L hc (fun _ ha => hL ha) g hp).1
    · intro P _ _ _ _ _ φ hf hlow B hb hB
      exact (factor h A₀ hA hL hc hp hf hlow hb hB).2
  · intro M hM g k
    rw [algebraicTranslate_eq, ambientLaw_apply]
    exact h.algebraic M ((proper_iff_complex M).mpr hM) g k

/-- The probability and dynamics in the opening sentence, the law and
entropy in (i), the obstructions and their persistence. The topological
part of (i) is in `Geometry`, which is independent of the input law. -/
structure Law (η : Measure Bits) (μ : Measure (K r)) : Prop where
  probability : IsProbabilityMeasure μ
  invariant : ∀ a, MeasurePreserving (translate a) μ μ
  ergodic : ∀ S : Set (K r), MeasurableSet S →
    (∀ a, (translate a) ⁻¹' S =ᵐ[μ] S) → μ S = 0 ∨ μ Sᶜ = 0
  factor_law : MeasurePreserving readShift μ η
  entropy : ∀ a : Parameters r,
    partitionEntropy μ (translate a) = (a.toAdd 0).natAbs * partitionEntropy η (shift 1)
  obstructions : Obstructions.{u} μ
  restriction : ∀ A : Subgroup (Parameters r), A.FiniteIndex →
    FiniteErgodicDecomposition.{u} μ A ∧
    ∀ S, InvariantAtom μ A S → Obstructions.{u} (component μ S)

theorem law [IsProbabilityMeasure η] (ht : Ergodic (shift 1) η)
    (h : Realizes.{u} η μ) : Law.{u} η μ := by
  haveI := h.probability
  obtain ⟨hi,he⟩ := (jointlyErgodic_iff_ae μ).mp h.ergodic
  refine ⟨h.probability, hi, he, h.factor_law, ?_, obstructions h.obstruction, ?_⟩
  · intro a
    rw [← ks_eq_partitionEntropy (hi a), ← ks_eq_partitionEntropy ht.toMeasurePreserving]
    exact h.entropy a
  · intro A hfin
    exact ⟨h.finite_decomposition A, fun S hS =>
      obstructions (((h.components A hfin).2 S hS).2.2.2)⟩

/-- All conclusions at a fixed rank. The rank in the paper is r + 2.
The construction is explicit except for the choices of the common observable
and the rotation angles. -/
def Statement (r : ℕ) : Prop :=
  (∃ F : X r → ℝ, Geometry r F) ∧
  (∀ (η : Measure Bits) [IsProbabilityMeasure η], Ergodic (shift 1) η →
    NullSingletonClass (η.map futureDigits) → Law.{u} η (realization r η)) ∧
  ∃ θ : Phase,
    (∀ (m : ℤ) (c : Fin (r+2) → ℤ),
      m • θ + ∑ i, c i • circleAngles r i = 0 → m = 0 ∧ c = 0) ∧
    let η := circleLaw θ
    let μ := realization r η
    IsProbabilityMeasure η ∧ Ergodic (shift 1) η ∧ NullSingletonClass (η.map futureDigits) ∧
    Law.{u} η μ ∧ PurePointSpectrum μ translate ∧
    (∀ a : Parameters r, partitionEntropy μ (translate a) = 0) ∧ StrictLaw translate μ

theorem statement (r : ℕ) : Statement.{u} r := by
  obtain ⟨hg,hr,_⟩ := BinaryShift.theorem2.{u} r
  refine ⟨hg, fun η _ ht hn => law ht (hr η ht ((atomlessFuture_iff η).mpr hn)), ?_⟩
  obtain ⟨θ,hd,hi⟩ := exists_independent_first r
  have ht := ergodic_circleLaw_of_dense hd
  have ha := circleLaw_atomless hd
  have h := hr (circleLaw θ) ht ha
  refine ⟨θ,hi,inferInstance,ht,(atomlessFuture_iff _).mp ha,law ht h,
    circle_purePoint r hd,?_,circle_strict r hd⟩
  intro a
  rw [← ks_eq_partitionEntropy (h.ergodic.1 a)]
  exact all_circle_entropy_zero θ a

/-- Theorem 2 with exactly the rank parameter and lower bound in the PDF.
The witness r counts the directions after the first two. -/
theorem theorem2 (R : ℕ) (hR : 2 ≤ R) :
    ∃ r : ℕ, R = r+2 ∧ Fintype.card (Idx (r+3)) = 2*R+2 ∧ Statement.{u} r := by
  refine ⟨R-2, by omega, ?_, statement _⟩
  simp [Idx]
  omega

end BinaryShift.Paper
