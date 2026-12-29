module

public import BinaryShift

@[expose] public noncomputable section
namespace BinaryShift
namespace Counterexample
open BinaryShift.Cycle MeasureTheory Entropy
universe u

variable {r : ℕ}

/-- On each positive-mass closed-subgroup orbit containing a finite-index
subaction, every continuous lower-rank group factor is constant on C. -/
def FactorRigidity (d : Parameters r →* G r) (C : Set (X r)) (ν : Measure (X r)) : Prop :=
  ∀ (A : Subgroup (Parameters r)) [A.FiniteIndex] (L : Subgroup (G r)),
    IsClosed (L : Set (G r)) → ∀ (hA : ∀ a ∈ A, d a ∈ L) (g : G r),
      0 < ν (orbit L g) →
      C ⊆ orbit L g ∧
      ∀ (P : Type u) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
        [T2Space P] [FirstCountableTopology P]
        (φ : L →* P), Continuous φ →
        NoDiscreteCopy (r+2) (φ.comp ((d.comp A.subtype).codRestrict L
          (fun x => hA _ x.property))).range →
        ∀ B : Subgroup P, IsClosed (B : Set P) →
        (∀ l : L, g⁻¹ * l.val * g ∈ lattice (Idx (r+3)) → φ l ∈ B) →
        ∃ c : P ⧸ B, ∀ l : L, (QuotientGroup.mk (l.val * g) : X r) ∈ C →
          (QuotientGroup.mk (φ l) : P ⧸ B) = c

/-- Orbit and factor rigidity, avoidance of all proper rational translates,
and mutual singularity to every almost homogeneous probability. -/
def Obstructions (d : Parameters r →* G r) (C : Set (X r)) (ν : Measure (X r)) : Prop :=
  FactorRigidity.{u} d C ν ∧
  (∀ M : RationalGroup (Idx (r+3)), M.Proper → ∀ g h : G r,
    ν (rationalTranslate M g h) = 0) ∧
  ∀ ρ : Measure (X r), IsProbabilityMeasure ρ → IsAlmostHomogeneous ρ → ν ⟂ₘ ρ

/-- The law above a shift input, including persistence under absolutely
continuous changes of measure and all finite-index restrictions. -/
def Extension (d : Parameters r →* G r) (C : Set (X r)) [MeasurableSpace C]
    (T : Parameters r → C → C) (π : C → Bits) (η : Measure Bits) (μ : Measure C) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ a, MeasurePreserving (T a) μ μ) ∧
  (∀ S : Set C, MeasurableSet S → (∀ a, T a ⁻¹' S = S) → μ S = 0 ∨ μ Sᶜ = 0) ∧
  MeasurePreserving π μ η ∧
  (∀ a : Parameters r, ks μ (T a) = (a.toAdd 0).natAbs * ks η (shift 1)) ∧
  (∀ ν : Measure C, ν ≪ μ → Obstructions.{u} d C (ν.map Subtype.val)) ∧
  ∀ A : Subgroup (Parameters r), A.FiniteIndex →
    ∃ (n : ℕ) (S : Fin n → Set C), 0 < n ∧ n ≤ A.index ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧ μ (⋃ i, S i)ᶜ = 0 ∧
      (∀ i j, μ (S i) = μ (S j)) ∧
      ∀ i, MeasurableSet (S i) ∧ 0 < μ (S i) ∧ (∀ a ∈ A, T a ⁻¹' S i = S i) ∧
        let ρ := (μ (S i))⁻¹ • μ.restrict (S i)
        IsProbabilityMeasure ρ ∧ (∀ a ∈ A, MeasurePreserving (T a) ρ ρ) ∧
        (∀ V, MeasurableSet V → (∀ a ∈ A, T a ⁻¹' V = V) → ρ V = 0 ∨ ρ Vᶜ = 0) ∧
        Obstructions.{u} d C (ρ.map Subtype.val)

theorem from_obstruction {ν : Measure (K r)} (h : Obstruction.{u} ν) :
    Obstructions.{u} (acting r) (carrierSet (r+3)) (ambientLaw ν) := by
  refine ⟨?_, ?_, h.singular⟩
  · intro A _ L hc hA g hp
    rw [ambientLaw_apply] at hp
    exact h.orbit_and_factor A L hc hA g hp
  · intro M hM g k
    rw [ambientLaw_apply]
    exact h.algebraic M hM g k

theorem from_realizes {η : Measure Bits} {μ : Measure (K r)} (h : Realizes.{u} η μ) :
    Extension.{u} (acting r) (carrierSet (r+3)) translate readShift η μ := by
  refine ⟨h.probability, h.ergodic.1, h.ergodic.2, h.factor_law, h.entropy,
    fun ν hac => from_obstruction (h.persists ν hac), ?_⟩
  intro A hfin
  obtain ⟨n,S,hn,hindex,hdisj,hcov,hat,heq,_,_,hs⟩ := h.finite_decomposition A
  refine ⟨n,S,hn,hindex,hdisj,hcov,heq,?_⟩
  intro i
  obtain ⟨hm,hstable,hpos,_⟩ := hat i
  obtain ⟨hp,hinv,herg,ho⟩ := hs i
  exact ⟨hm,hpos,hstable,hp,hinv,herg,from_obstruction ho⟩

/-- Theorem 2 in existential form, together with the zero-entropy
counterexample on the full quotient. C, T, π, F and the diagonal group d
are fixed before choosing the binary input law. -/
theorem unrestricted (R : ℕ) (hR : 2 ≤ R) :
    ∃ r : ℕ, R = r+2 ∧ Fintype.card (Idx (r+3)) = 2*R+2 ∧
      DiscreteTopology (lattice (Idx (r+3))) ∧
      ∃ (d : Parameters r →* G r) (C : Set (X r)) (T : Parameters r → C → C)
        (π : C → Bits) (F : X r → ℝ),
        letI : MeasurableSpace C := borel C
        Function.Injective d ∧ (∀ a : Parameters r, ∀ i j, i ≠ j → d a i j = 0) ∧
        IsClosed (d.range : Set (G r)) ∧ DiscreteTopology d.range ∧ IsCompact C ∧
        (∀ a : Parameters r, (fun x : X r => d a • x) '' C = C) ∧
        (∀ a : Parameters r, ∀ x : C, (T a x).val = d a • x.val) ∧
        Continuous π ∧ Function.Surjective π ∧
        (∀ a : Parameters r, ∀ x : C, π (T a x) = shift (a.toAdd 0) (π x)) ∧
        SmoothObservable F ∧ HasCompactSupport F ∧ (∀ x : C, F x.val = (digit (π x) 0 : ℝ)) ∧
        (∀ (η : Measure Bits) [IsProbabilityMeasure η], Ergodic (shift 1) η →
          AtomlessFuture η → ∃ μ : Measure C, Extension.{u} d C T π η μ) ∧
        (∃ (η : Measure Bits) (μ : Measure C), IsProbabilityMeasure η ∧
          Ergodic (shift 1) η ∧ AtomlessFuture η ∧ Extension.{u} d C T π η μ ∧
          PurePointSpectrum μ T ∧ (∀ a, ks μ (T a) = 0) ∧ StrictLaw T μ) ∧
        ∃ ν : Measure (X r), IsProbabilityMeasure ν ∧
          IsCompact ν.support ∧ ν.support ⊆ C ∧
          (∀ a, MeasurePreserving (fun x => d a • x) ν ν) ∧
          (∀ S : Set (X r), MeasurableSet S → (∀ a, (fun x => d a • x) ⁻¹' S = S) →
            ν S = 0 ∨ ν Sᶜ = 0) ∧
          (∀ a, ks ν (fun x => d a • x) = 0) ∧
          ¬IsHomogeneous ν ∧ ¬IsAlmostHomogeneous ν ∧ Obstructions.{u} d C ν := by
  let r := R - 2
  have hr : R = r+2 := by unfold r; omega
  obtain ⟨⟨F,hg⟩,hrz,η,hη,he,ha,hl,_,hz,hp,hs⟩ := BinaryShift.theorem2.{u} r
  refine ⟨r, hr, hg.dimension.trans (by rw [← hr]), hg.discrete_Γ,
    acting r, carrierSet (r+3), translate, readShift, F, hg.faithful, hg.diagonal,
    hg.closed, hg.discrete, hg.compact, hg.invariant, hg.action, hg.continuous, hg.onto,
    hg.intertwining, hg.smooth, hg.compact_support, hg.digit_zero, ?_,
    ⟨η, realization r η, hη, he, ha, from_realizes hl, hp, hz, hs⟩, ?_⟩
  · intro ξ _ ht hf
    exact ⟨realization r ξ,from_realizes (hrz ξ ht hf)⟩
  · obtain ⟨_,ν,hν,hk,hsub,hi,herg,hh,hn,hna,hsg,hal,hf⟩ := BinaryShift.counterexample.{u} r
    refine ⟨ν,hν,hk,hsub,hi,herg,hh,hn,hna,?_,hal,hsg⟩
    intro A _ L hc hA g hpos
    exact (hf A L hc hA g hpos).2

/-- Lemma 3. Transvections on the edges of a strongly connected directed
graph generate the whole special linear group over any field. -/
theorem edge_generation {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (H : Subgroup (Matrix.SpecialLinearGroup ι K))
    (E : ι → ι → Prop) (hconn : ∀ i j, Relation.ReflTransGen E i j)
    (hE : ∀ i j, E i j → ∀ (h : i ≠ j) (t : K),
      (⟨Matrix.transvection i j t, Matrix.det_transvection_of_ne i j h t⟩ :
        Matrix.SpecialLinearGroup ι K) ∈ H) :
    H = ⊤ := by
  exact BinaryShift.Cycle.eq_top_of_strongly_connected H E hconn hE

end Counterexample
end BinaryShift
