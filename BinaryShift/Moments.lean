module

public import BinaryShift.Conclusion

@[expose] public section


/-!
# Centered moments of the digit observable

For the binary input of Theorem 2, all finite centered joint moments of
the smooth observable on the compact carrier agree with those of the input
digits. Positions may coincide, and their first coordinates may have either sign.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory
universe u

variable {r : ℕ} {F : X r → ℝ} {η : Measure Bits} {μ : Measure (K r)}

private theorem continuous_digit_real (n : ℤ) :
    Continuous (fun e : Bits => (digit e n : ℝ)) :=
  (continuous_of_discreteTopology (f := fun b : Bool => ((if b then 1 else 0 : ℕ) : ℝ))).comp
    (continuous_apply n)

private theorem Realizes.integral_input (h : Realizes.{u} η μ)
    {g : Bits → ℝ} (hg : Continuous g) :
    (∫ x, g (readShift x) ∂μ) = ∫ e, g e ∂η := by
  rw [← h.factor_law.map_eq, integral_map h.factor_law.measurable.aemeasurable
    hg.aestronglyMeasurable]

/-- The common mean used for centering the observable and the input digit. -/
theorem Realizes.input_mean (h : Realizes.{u} η μ) (hF : Geometry r F) :
    (∫ x : K r, F x.val ∂μ) = ∫ e, (digit e 0 : ℝ) ∂η := by
  simp_rw [hF.digit_zero]
  exact h.integral_input (continuous_digit_real 0)

/-- Centered moments of arbitrary finite order, for arbitrary positions. -/
theorem Realizes.centered_moment (h : Realizes.{u} η μ) (hF : Geometry r F)
    {ι : Type*} [Fintype ι] (a : ι → Parameters r) :
    (∫ x, ∏ i, (F (translate (a i) x).val - ∫ y : K r, F y.val ∂μ) ∂μ) =
      ∫ e, ∏ i, ((digit e ((a i).toAdd 0) : ℝ) - ∫ f, (digit f 0 : ℝ) ∂η) ∂η := by
  have he (b : Parameters r) (x : K r) :
      F (translate b x).val = (digit (readShift x) (b.toAdd 0) : ℝ) := by
    rw [hF.digit_zero, hF.intertwining]
    simp [digit]
  simp_rw [h.input_mean hF, he]
  exact h.integral_input (g := fun e => ∏ i,
    ((digit e ((a i).toAdd 0) : ℝ) - ∫ f, (digit f 0 : ℝ) ∂η))
    (continuous_finsetProd _ fun _ _ => (continuous_digit_real _).sub continuous_const)

/-- In particular, two-point covariances are inherited from the input. -/
theorem Realizes.covariance (h : Realizes.{u} η μ) (hF : Geometry r F)
    (a b : Parameters r) :
    (∫ x, (F (translate a x).val - ∫ y : K r, F y.val ∂μ) *
      (F (translate b x).val - ∫ y : K r, F y.val ∂μ) ∂μ) =
      ∫ e, ((digit e (a.toAdd 0) : ℝ) - ∫ f, (digit f 0 : ℝ) ∂η) *
        ((digit e (b.toAdd 0) : ℝ) - ∫ f, (digit f 0 : ℝ) ∂η) ∂η := by
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    h.centered_moment hF ![a, b]

end BinaryShift
