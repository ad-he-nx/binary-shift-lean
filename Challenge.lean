module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Counterexamples to a conjecture of Einsiedler and Lindenstrauss

The principal statement is `BinaryShift.Counterexample.unrestricted`.
The rank is R = r + 2. A single diagonal group and compact carrier
realize every ergodic binary input with nonatomic future. A zero-entropy
example defeats homogeneity and lower-rank factor alternatives on the
arithmetic quotient. The carrier, action, extension and observable are
existential witnesses. The second target is Lemma 3 on generation by directed edges.
-/
@[expose] public noncomputable section
namespace BinaryShift
open MeasureTheory Matrix Filter
open scoped ENNReal
abbrev Places := ℝ × ℚ_[3]
def frac3 (a : ℤ) (n : ℕ) : Places :=
  ((a : ℝ) / 3 ^ n, (a : ℚ_[3]) / 3 ^ n)

/-- The diagonal copy of ℤ[1/3]. The same numerator and denominator
are used at both places. -/
def integers : Subring Places where
  carrier := {x | ∃ a n, x = frac3 a n}
  zero_mem' := ⟨0, 0, by simp [frac3]; rfl⟩
  one_mem' := ⟨1, 0, by simp [frac3]; rfl⟩
  neg_mem' := by
    rintro _ ⟨a,n,rfl⟩
    exact ⟨-a,n, by simp [frac3, neg_div]⟩
  add_mem' := by
    rintro _ _ ⟨a,n,rfl⟩ ⟨b,m,rfl⟩
    refine ⟨a * 3^m + b * 3^n, n+m, ?_⟩
    ext <;> simp only [frac3, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_mul,
       Int.cast_pow, Int.cast_ofNat, pow_add] <;> field_simp
  mul_mem' := by
    rintro _ _ ⟨a,n,rfl⟩ ⟨b,m,rfl⟩
    refine ⟨a*b,n+m,?_⟩
    simp [frac3, pow_add, div_mul_div_comm]
variable (ι : Type) [Fintype ι] [DecidableEq ι]
abbrev Ambient := SpecialLinearGroup ι Places

/-- Literally the image of the special linear group over the diagonal ring. -/
def lattice : Subgroup (Ambient ι) :=
  (SpecialLinearGroup.map integers.subtype).range
abbrev Space := Ambient ι ⧸ lattice ι

namespace Cycle
/-- Each of the s blocks has two coordinates. -/
abbrev Idx (s : ℕ) := Fin s × Bool
end Cycle
open BinaryShift.Cycle
abbrev G (r : ℕ) := Ambient (Idx (r+3))
abbrev X (r : ℕ) := Space (Idx (r+3))

instance quotientMeasurableSpace (r : ℕ) : MeasurableSpace (X r) := borel (X r)
instance quotientBorelSpace (r : ℕ) : BorelSpace (X r) := ⟨rfl⟩
abbrev RankLattice (r : ℕ) := Multiplicative (Fin r → ℤ)
abbrev Parameters (r : ℕ) := RankLattice (r+2)

section
universe u_2
variable {P : Type u_2} [Group P] [TopologicalSpace P]

/-- Rank is tested on a subgroup of the target group, before taking cosets. -/
def NoDiscreteCopy (r : ℕ) (H : Subgroup P) : Prop :=
  ¬ ∃ g : RankLattice r →* P, Function.Injective g ∧ DiscreteTopology g.range ∧ g.range ≤ H
end

section
variable {s : ℕ} [NeZero s]

/-- The orbit based at gΓ. -/
def orbit (L : Subgroup (Ambient (Idx s))) (g : Ambient (Idx s)) :
    Set (Space (Idx s)) :=
  {x | ∃ l : L, x = QuotientGroup.mk (l.val * g)}
variable {ι}

/-- Equations and their groups of points. -/
structure RationalGroup (ι : Type) [Fintype ι] [DecidableEq ι] where
  equations : Set (MvPolynomial (ι × ι) ℚ)
  points (K : Type) [Field K] [CharZero K] : Subgroup (SpecialLinearGroup ι K)
  mem_points (K : Type) [Field K] [CharZero K] (g : SpecialLinearGroup ι K) :
    g ∈ points K ↔ ∀ p ∈ equations,
      MvPolynomial.eval₂ (algebraMap ℚ K) (fun ij => g ij.1 ij.2) p = 0
namespace RationalGroup
def Proper (M : RationalGroup ι) : Prop :=
  ¬ ∀ (K : Type) [Field K] [CharZero K], M.points K = ⊤
end RationalGroup

def realMap : Ambient (Idx s) →* SpecialLinearGroup (Idx s) ℝ :=
  SpecialLinearGroup.map (RingHom.fst _ _)
abbrev LocalSL (s : ℕ) := SpecialLinearGroup (Idx s) ℚ_[3]
def finiteMap : Ambient (Idx s) →* LocalSL s :=
  SpecialLinearGroup.map (RingHom.snd _ _)

/-- The image of g M(ℝ × ℚ₃) h under the quotient projection. -/
def rationalTranslate (M : RationalGroup (Idx s)) (g h : Ambient (Idx s)) :
    Set (Space (Idx s)) :=
  {x | ∃ y : Ambient (Idx s), realMap y ∈ M.points ℝ ∧ finiteMap y ∈ M.points ℚ_[3] ∧
    x = QuotientGroup.mk (g * y * h)}
variable [MeasurableSpace (Space (Idx s))] [BorelSpace (Space (Idx s))]

/-- Homogeneity in the sense of Section 1. -/
def IsHomogeneous (ν : Measure (Space (Idx s))) : Prop :=
  ∃ (L : Subgroup (Ambient (Idx s))) (g : Ambient (Idx s)),
    IsClosed (L : Set (Ambient (Idx s))) ∧
    (∀ a ∈ L, MeasurePreserving (fun x => a • x) ν ν) ∧
    ν {x | ∃ l : L, x = QuotientGroup.mk (l.val * g)}ᶜ = 0

/-- An average of translates of m over a homogeneous probability on J/H. -/
def IsAverage (J : Subgroup (Ambient (Idx s))) (m ν : Measure (Space (Idx s))) : Prop :=
  ∃ H : Subgroup J, (∀ a ∈ H, MeasurePreserving (fun x => a.val • x) m m) ∧
    letI := borel (J ⧸ H)
    ∃ ρ : Measure (J ⧸ H), IsProbabilityMeasure ρ ∧
      (∀ a : J, MeasurePreserving (fun x => a • x) ρ ρ) ∧
      ∀ E : Set (Space (Idx s)), MeasurableSet E →
        ν E = ∫⁻ q : J ⧸ H, m ((fun x => q.out.val • x) ⁻¹' E) ∂ρ

/-- Almost homogeneous as in §1. Taking H equal to the full stabilizer
in J gives the precise indexing space in (2). -/
def IsAlmostHomogeneous (ν : Measure (Space (Idx s))) : Prop :=
  ∃ (m : Measure (Space (Idx s))) (J : Subgroup (Ambient (Idx s))),
    IsProbabilityMeasure m ∧ IsHomogeneous m ∧
    IsClosed (J : Set (Ambient (Idx s))) ∧ IsAverage J m ν
end

section
open scoped ContDiff Topology
variable {s : ℕ}
abbrev RealEntries (s : ℕ) := Idx s → Idx s → ℝ
def realEntries (a : Ambient (Idx s)) : RealEntries s := fun i j => (a i j).1

/-- Smooth in real matrix entries and locally constant in finite-place entries. -/
def SmoothObservable (F : Space (Idx s) → ℝ) : Prop :=
  ∀ a : Ambient (Idx s), ∃ f : RealEntries s → ℝ, ContDiff ℝ ∞ f ∧
    ∀ᶠ g in 𝓝 a, F (QuotientGroup.mk g) = f (realEntries g)
end
abbrev Bits := ℤ → Bool
def digit (e : Bits) (i : ℤ) : ℕ := if e i then 1 else 0
def shift (n : ℤ) (e : Bits) : Bits := fun i => e (i + n)

/-- Each specified future has zero mass. -/
def AtomlessFuture (η : Measure Bits) : Prop :=
  ∀ w : ℕ → Bool, η {e | ∀ n : ℕ, e (n : ℤ) = w n} = 0

namespace Entropy
variable {X α : Type} [MeasurableSpace X]
def H (μ : Measure X) [Fintype α] (f : X → α) : ℝ :=
  ∑ a : α, Real.negMulLog (μ.real (f ⁻¹' {a}))
def names (T : X → X) (f : X → α) (n : ℕ) (x : X) (i : Fin n) : α :=
  f (T^[i.val] x)

def Bound (μ : Measure X) (T : X → X) (h : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : X → α), Measurable f → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, H μ (names T f n) ≤ n * (h + ε)

def ks (μ : Measure X) (T : X → X) : ℝ≥0∞ :=
  ⨅ b : {h : ℝ // 0 ≤ h ∧ Bound μ T h}, ENNReal.ofReal b.val
end Entropy

section
open Submodule Set
variable {A X : Type} [TopologicalSpace X] [MeasurableSpace X]

/-- The probability is invariant, every orbit in its support is dense there,
and every invariant probability carried by that support equals it. -/
structure StrictLaw (T : A → X → X) (μ : Measure X) : Prop where
  invariant : ∀ a, MeasurePreserving (T a) μ μ
  mapsTo : ∀ a, MapsTo (T a) μ.support μ.support
  minimal : ∀ x ∈ μ.support, closure (range fun a => T a x) = μ.support
  unique : ∀ ρ : Measure X, IsProbabilityMeasure ρ → μ.support ∈ ae ρ →
    (∀ a, MeasurePreserving (T a) ρ ρ) → ρ = μ

/-- The complex linear span of all simultaneous Koopman eigenvectors is
dense in L², with eigenvalues of modulus one. -/
def PurePointSpectrum {Y A : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (T : A → Y → Y) : Prop :=
  ∃ h : ∀ a, MeasurePreserving (T a) μ μ,
    (span ℂ {f : Lp ℂ 2 μ | f ≠ 0 ∧ ∀ a, ∃ z : ℂ, ‖z‖ = 1 ∧
      Lp.compMeasurePreserving (T a) (h a) f = z • f}).topologicalClosure = ⊤
end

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
  sorry

/-- Lemma 3. Transvections on the edges of a strongly connected directed
graph generate the whole special linear group over any field. -/
theorem edge_generation {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (H : Subgroup (Matrix.SpecialLinearGroup ι K))
    (E : ι → ι → Prop) (hconn : ∀ i j, Relation.ReflTransGen E i j)
    (hE : ∀ i j, E i j → ∀ (h : i ≠ j) (t : K),
      (⟨Matrix.transvection i j t, Matrix.det_transvection_of_ne i j h t⟩ :
        Matrix.SpecialLinearGroup ι K) ∈ H) :
    H = ⊤ := by
  sorry

end Counterexample
end BinaryShift
