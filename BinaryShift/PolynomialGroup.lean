module

public import BinaryShift.Twists
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section


/-!
# Algebraic subgroups and polynomial curves

All equations are multivariate polynomials in the entries of actual matrices.
Here "algebraic" refers to the set of points over the stated field. The system
of defining equations may be infinite.
-/

namespace BinaryShift
open Matrix Polynomial Cycle

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- Equations inside the special linear group, with coefficients in the local field. -/
def IsPolynomialGroup (H : Subgroup (SpecialLinearGroup ι K)) : Prop :=
  ∃ E : Set (MvPolynomial (ι × ι) K), ∀ g : SpecialLinearGroup ι K,
    g ∈ H ↔ ∀ p ∈ E, MvPolynomial.eval (fun ij => g ij.1 ij.2) p = 0

theorem IsPolynomialGroup.closed [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {H : Subgroup (SpecialLinearGroup ι K)} (h : IsPolynomialGroup H) :
    IsClosed (H : Set (SpecialLinearGroup ι K)) := by
  obtain ⟨E, hE⟩ := h
  have he : (H : Set (SpecialLinearGroup ι K)) =
      ⋂ p ∈ E, {g : SpecialLinearGroup ι K |
        MvPolynomial.eval (fun ij => g ij.1 ij.2) p = 0} := by
    ext g
    simp [hE]
  rw [he]
  refine isClosed_biInter fun p hp => isClosed_eq ?_ continuous_const
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p ij hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtypeVal))

/-- Substitution of one-variable polynomial entries yields a one-variable
polynomial, uniformly for all parameter values. -/
theorem curve_poly {σ : Type*} (A : σ → K[X]) (p : MvPolynomial σ K) :
    ∃ q : K[X], ∀ t : K, MvPolynomial.eval (fun ij => (A ij).eval t) p = q.eval t := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨f + g, fun t => by rw [map_add, hf, hg, eval_add]⟩
  | mul_X p ij hp =>
    obtain ⟨f, hf⟩ := hp
    exact ⟨f * A ij, fun t => by rw [map_mul, hf, MvPolynomial.eval_X, eval_mul]⟩

theorem IsPolynomialGroup.curve {H : Subgroup (SpecialLinearGroup ι K)}
    (h : IsPolynomialGroup H) (f : K → SpecialLinearGroup ι K) (A : Matrix ι ι K[X])
    (hf : ∀ t : K, (f t).val = (evalRingHom t).mapMatrix A)
    (hinf : Set.Infinite {t : K | f t ∈ H}) : ∀ t, f t ∈ H := by
  obtain ⟨E, hE⟩ := h
  intro t
  rw [hE]
  intro p hp
  obtain ⟨q, hq⟩ := curve_poly (fun ij : ι × ι => A ij.1 ij.2) p
  have he (r : K) : MvPolynomial.eval (fun ij => f r ij.1 ij.2) p = q.eval r := by
    change MvPolynomial.eval (fun ij => (f r).val ij.1 ij.2) p = _
    rw [hf]
    exact hq r
  have hz : q = 0 := by
    apply q.eq_zero_of_infinite_isRoot
    apply hinf.mono
    intro r hr
    change q.eval r = 0
    rw [← he]
    exact (hE _).mp hr p hp
  rw [he, hz, eval_zero]

variable {s : ℕ} [NeZero s]

/-- The arithmetic edge direction, conjugated by any fixed matrix, has
polynomial entries. -/
theorem IsPolynomialGroup.edge {H : Subgroup (SpecialLinearGroup (Idx s) K)}
    (h : IsPolynomialGroup H) (i : Fin s) (g : SpecialLinearGroup (Idx s) K)
    (hinf : Set.Infinite {t : K | g * unipotent (Pi.single i t) * g⁻¹ ∈ H}) :
    ∀ t : K, g * unipotent (Pi.single i t) * g⁻¹ ∈ H := by
  let A : Matrix (Idx s) (Idx s) K[X] :=
    C.mapMatrix g.val * U (Pi.single i X) * C.mapMatrix (g⁻¹).val
  refine h.curve (fun t => g * unipotent (Pi.single i t) * g⁻¹) A ?_ hinf
  intro t
  have hC (M : Matrix (Idx s) (Idx s) K) :
      (evalRingHom t).mapMatrix (C.mapMatrix M) = M := by
    ext a b
    change (C (M a b)).eval t = _
    rw [eval_C]
  have hU : (evalRingHom t).mapMatrix (U (Pi.single i X)) = U (Pi.single i t) := by
    ext a b
    change (U (Pi.single i (X : K[X])) a b).eval t = _
    rw [U_apply, U_apply]
    simp only [Pi.single_apply, eval_add]
    split_ifs <;> simp
  unfold A
  rw [map_mul, map_mul, hC, hC, hU]
  rfl

end BinaryShift
