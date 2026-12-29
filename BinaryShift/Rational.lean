module

public import BinaryShift.Algebraic

@[expose] public section


/-!
# Proper rational algebraic translates

A rational algebraic subgroup is encoded by a common system of rational
equations and the subgroup of solutions in each characteristic-zero field.
Properness means that some field has a point of the ambient group outside
the solutions. Properness over the 3-adics is a conclusion proved below.
-/

noncomputable section
namespace BinaryShift
open Matrix Polynomial Cycle MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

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

theorem polynomial (M : RationalGroup ι) (K : Type) [Field K] [CharZero K] :
    IsPolynomialGroup (M.points K) := by
  refine ⟨(MvPolynomial.map (algebraMap ℚ K)) '' M.equations, fun g => ?_⟩
  rw [M.mem_points]
  constructor
  · rintro h _ ⟨p,hp,rfl⟩
    rw [← MvPolynomial.eval₂_eq_eval_map]
    exact h p hp
  · intro h p hp
    rw [MvPolynomial.eval₂_eq_eval_map]
    exact h _ ⟨p,hp,rfl⟩

/-- Substitution along an elementary root line commutes with base extension. -/
private theorem root_eval (i j : ι) (h : i ≠ j) (p : MvPolynomial (ι × ι) ℚ) :
    ∃ q : ℚ[X], ∀ (K : Type) [Field K] [CharZero K] (t : K),
      MvPolynomial.eval₂ (algebraMap ℚ K) (fun ij => root i j h t ij.1 ij.2) p =
        q.eval₂ (algebraMap ℚ K) t := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, fun K _ _ t => by rw [MvPolynomial.eval₂_C, eval₂_C]⟩
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨f + g, fun K _ _ t => by rw [MvPolynomial.eval₂_add, hf, hg, eval₂_add]⟩
  | mul_X p ij hp =>
    obtain ⟨f,hf⟩ := hp
    refine ⟨f * transvection i j (X : ℚ[X]) ij.1 ij.2, fun K _ _ t => ?_⟩
    rw [MvPolynomial.eval₂_mul, hf, MvPolynomial.eval₂_X, eval₂_mul]
    change _ * transvection i j t ij.1 ij.2 = _
    simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply,
      eval₂_add]
    split_ifs <;> simp

/-- If the entire special linear group solves the equations over one
characteristic-zero field, it does so over every such field. -/
theorem top_transfer (M : RationalGroup ι) {K : Type} [Field K] [CharZero K]
    (hK : M.points K = ⊤) (F : Type) [Field F] [CharZero F] : M.points F = ⊤ := by
  apply eq_top_of_strongly_connected (M.points F) (fun _ _ => True)
    (fun _ _ => Relation.ReflTransGen.single trivial)
  intro i j _ hij t
  rw [M.mem_points]
  intro p hp
  obtain ⟨q,hq⟩ := root_eval i j hij p
  have hz : q.map (algebraMap ℚ K) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    haveI : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
    apply Set.infinite_univ.mono
    intro x _
    change (q.map (algebraMap ℚ K)).eval x = 0
    rw [eval_map, ← hq]
    exact (M.mem_points K _).mp (by rw [hK]; trivial) p hp
  have eq : q = 0 :=
    Polynomial.map_injective _ (algebraMap ℚ K).injective (hz.trans (Polynomial.map_zero _).symm)
  rw [hq, eq, eval₂_zero]

theorem points_ne_top {M : RationalGroup ι} (h : M.Proper)
    (K : Type) [Field K] [CharZero K] : M.points K ≠ ⊤ :=
  fun he => h (M.top_transfer he)

end RationalGroup

variable {s : ℕ} [NeZero s]

/-- The image of g M(ℝ × ℚ₃) h under the quotient projection. -/
def rationalTranslate (M : RationalGroup (Idx s)) (g h : Ambient (Idx s)) :
    Set (Space (Idx s)) :=
  {x | ∃ y : Ambient (Idx s), realMap y ∈ M.points ℝ ∧ finiteMap y ∈ M.points ℚ_[3] ∧
    x = QuotientGroup.mk (g * y * h)}

omit [NeZero s] in
theorem rationalTranslate_subset (M : RationalGroup (Idx s)) (g h : Ambient (Idx s)) :
    rationalTranslate M g h ⊆ finiteTranslate (M.points ℚ_[3]) g h :=
  fun _ ⟨y, _, hy, he⟩ => ⟨y, hy, he⟩

variable [MeasurableSpace rotations] {μ : Measure rotations} [NullSingletonClass μ]
    {η : Fin s → Measure Bits} [∀ i, IsProbabilityMeasure (η i)]

theorem rationalTranslate_preimage_null [OpensMeasurableSpace rotations] (hs : 2 ≤ s)
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (ha : ∀ i, AtomlessFuture (η i))
    {M : RationalGroup (Idx s)} (hM : M.Proper) (g h : Ambient (Idx s)) :
    μ.prod (Measure.pi η) (phi ⁻¹' rationalTranslate M g h) = 0 :=
  measure_mono_null (Set.preimage_mono (rationalTranslate_subset M g h))
    (finiteTranslate_preimage_null hs hinv ha (M.polynomial ℚ_[3])
      (M.points_ne_top hM ℚ_[3]) g h)

/-- **Theorem 2(iii), algebraic translates**. The law of the embedded independent
product gives mass zero to each double translate of every proper rational
algebraic subgroup. This holds for any atomless twist law and stationary binary
component laws with atomless futures. -/
theorem rationalTranslate_null [BorelSpace rotations] [MeasurableSpace (Space (Idx s))]
    [BorelSpace (Space (Idx s))] (hs : 2 ≤ s)
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (ha : ∀ i, AtomlessFuture (η i))
    {M : RationalGroup (Idx s)} (hM : M.Proper) (g h : Ambient (Idx s)) :
    ((μ.prod (Measure.pi η)).map phi) (rationalTranslate M g h) = 0 := by
  rw [phi_embedding.measurableEmbedding.map_apply]
  exact rationalTranslate_preimage_null hs hinv ha hM g h

end BinaryShift
