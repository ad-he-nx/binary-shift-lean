module

public import BinaryShift.AmbientLaw

@[expose] public section


/-!
# Rational equations in the two-place coefficient ring

The subgroup in Theorem 2(iii) is defined by a common family of rational
polynomials. Properness can be checked on complex points. Evaluating these
polynomials over the product ring uses the diagonal map on coefficients.
-/

noncomputable section
namespace BinaryShift.Paper
open Cycle MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem proper_iff_complex (M : RationalGroup ι) :
    M.Proper ↔ M.points ℂ ≠ ⊤ :=
  ⟨fun h => RationalGroup.points_ne_top h ℂ, fun h hall => h (hall ℂ)⟩

theorem diagonal_rational (t : ℚ) :
    algebraMap ℚ Places t = ((t : ℝ), (t : ℚ_[3])) := rfl

/-- Each component of the evaluation in K is the corresponding local evaluation. -/
theorem eval_places (y : G r) (p : MvPolynomial (Idx (r+3) × Idx (r+3)) ℚ) :
    eval₂ (algebraMap ℚ Places) (fun ij => y ij.1 ij.2) p =
      (eval₂ (algebraMap ℚ ℝ) (fun ij => realMap y ij.1 ij.2) p,
        eval₂ (algebraMap ℚ ℚ_[3]) (fun ij => finiteMap y ij.1 ij.2) p) := by
  apply Prod.ext
  · exact eval₂_comp_left (RingHom.fst ℝ ℚ_[3]) (algebraMap ℚ Places) _ p
  · exact eval₂_comp_left (RingHom.snd ℝ ℚ_[3]) (algebraMap ℚ Places) _ p

theorem mem_points_iff (M : RationalGroup (Idx (r+3))) (y : G r) :
    realMap y ∈ M.points ℝ ∧ finiteMap y ∈ M.points ℚ_[3] ↔
      ∀ p ∈ M.equations, eval₂ (algebraMap ℚ Places) (fun ij => y ij.1 ij.2) p = 0 := by
  rw [M.mem_points, M.mem_points]
  constructor
  · rintro ⟨h₁,h₂⟩ p hp
    rw [eval_places, h₁ p hp, h₂ p hp]
    rfl
  · intro h
    simp_rw [eval_places] at h
    exact ⟨fun p hp => congrArg Prod.fst (h p hp), fun p hp => congrArg Prod.snd (h p hp)⟩

/-- The image of g M(K) h under the right-coset projection. -/
def algebraicTranslate (M : RationalGroup (Idx (r+3))) (g h : G r) : Set (X r) :=
  {x | ∃ y : G r, (∀ p ∈ M.equations,
      eval₂ (algebraMap ℚ Places) (fun ij => y ij.1 ij.2) p = 0) ∧
    x = QuotientGroup.mk (g * y * h)}

theorem algebraicTranslate_eq (M : RationalGroup (Idx (r+3))) (g h : G r) :
    algebraicTranslate M g h = rationalTranslate M g h := by
  ext x
  simp only [algebraicTranslate, rationalTranslate, Set.mem_setOf, ← mem_points_iff, and_assoc]

end BinaryShift.Paper
