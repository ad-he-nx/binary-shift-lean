module

public import BinaryShift.FiniteProjection

@[expose] public section


/-! Uniform control of positive powers at the finite place. -/
namespace BinaryShift
open Filter Topology Cycle

private theorem sum_bound {ι : Type} (f : ι → ℚ_[3]) (t : Finset ι) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i, ‖f i‖ < ε) : ‖∑ i ∈ t, f i‖ < ε := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt (h _) ih)

private theorem powers_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ_[3]) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1)
    (h : ∀ i j, ‖(M - 1) i j‖ < ε) (k : ℕ) :
    ∀ i j, ‖(M ^ k - 1) i j‖ < ε := by
  have hb (i j) : ‖M i j‖ ≤ 1 := by
    have hex : ‖(1 : Matrix ι ι ℚ_[3]) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    have ht := (Padic.nonarchimedean ((M - 1) i j) ((1 : Matrix ι ι ℚ_[3]) i j)).trans
      (max_le ((h i j).le.trans he) hex)
    simpa using ht
  induction k with
  | zero => simp [hε]
  | succ k ih =>
    intro i j
    rw [show M ^ (k + 1) - 1 = (M ^ k - 1) * M + (M - 1) by
      rw [pow_succ, sub_mul, one_mul, sub_add_sub_cancel], Matrix.add_apply, Matrix.mul_apply]
    apply lt_of_le_of_lt (Padic.nonarchimedean _ _)
    refine max_lt (sum_bound _ _ hε ?_) (h i j)
    intro l
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hb _ _)) (ih i l)

/-- The powers may grow arbitrarily fast because of the ultrametric inequality. -/
theorem finite_powers_tendsto {s : ℕ} {a : ℕ → Ambient (Idx s)}
    (ha : Tendsto a atTop (𝓝 1)) (k : ℕ → ℕ) :
    Tendsto (fun n => finiteMap (a n ^ k n)) atTop (𝓝 1) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min ε 1
  have hd : 0 < δ := lt_min hε one_pos
  have ht : ∀ᶠ n in atTop, ∀ i j : Idx s, ‖((finiteMap (a n)).val - 1) i j‖ < δ := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun q => ?_
    have H := ((continuous_entry p q).snd.tendsto (1 : Ambient (Idx s))).comp ha
    have H' := Metric.tendsto_nhds.mp H δ hd
    simp only [Function.comp_def, dist_eq_norm] at H'
    have he : ((1 : Ambient (Idx s)) p q).2 = (1 : Matrix _ _ ℚ_[3]) p q := by
      rw [← finiteMap_apply, map_one]
      rfl
    rw [he] at H'
    exact H'
  filter_upwards [ht] with n hn
  change dist ((finiteMap (a n ^ k n)).val i j) ((1 : Matrix _ _ ℚ_[3]) i j) < ε
  rw [dist_eq_norm, map_pow, Matrix.SpecialLinearGroup.coe_pow]
  exact (powers_bound _ hd (min_le_right _ _) hn (k n) i j).trans_le (min_le_left _ _)

end BinaryShift
