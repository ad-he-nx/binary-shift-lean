module

public import BinaryShift.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
The finite coordinate of the binary coding in §§2 and 5.
The leading digit is recovered by reduction modulo the open unit ball.
All series arguments work with any nonzero base of norm less than one.
-/
noncomputable section
namespace BinaryShift

/-- At position `n = 0` we read the units digit from time `-1`. -/
def pastTerm (q : ℚ_[3]) (n : ℕ) (e : Bits) : ℚ_[3] :=
  q ^ n * digit e (-(n : ℤ) - 1)

/-- The sign makes the carry the same at the real and finite places. -/
def pastBase (q : ℚ_[3]) (e : Bits) : ℚ_[3] :=
  -(∑' n : ℕ, pastTerm q n e)

theorem norm_pastTerm_le (q : ℚ_[3]) (n : ℕ) (e : Bits) :
    ‖pastTerm q n e‖ ≤ ‖q‖ ^ n := by
  unfold pastTerm
  rw [norm_mul, norm_pow]
  apply mul_le_of_le_one_right (by positivity)
  unfold digit
  split <;> simp

theorem summable_pastTerm {q : ℚ_[3]} (hq : ‖q‖ < 1) (e : Bits) :
    Summable fun n : ℕ => pastTerm q n e :=
  (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded
    (fun n => norm_pastTerm_le q n e)

theorem continuous_pastBase {q : ℚ_[3]} (hq : ‖q‖ < 1) :
    Continuous (pastBase q) := by
  unfold pastBase
  refine (continuous_tsum (f := pastTerm q) ?_
    (summable_geometric_of_lt_one (norm_nonneg q) hq) (norm_pastTerm_le q)).neg
  intro n
  let d : Bool → ℚ_[3] := fun b => ↑(if b then (1 : ℕ) else 0)
  have hc : Continuous d := continuous_of_discreteTopology
  exact continuous_const.mul (hc.comp (continuous_apply (-(n : ℤ) - 1)))

theorem norm_pastBase_le {q : ℚ_[3]} (hq : ‖q‖ < 1) (e : Bits) :
    ‖pastBase q e‖ ≤ 1 := by
  rw [pastBase, norm_neg]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun n =>
    (norm_pastTerm_le q n e).trans (pow_le_one₀ (norm_nonneg _) hq.le)

theorem pastBase_shift {q : ℚ_[3]} (hq : ‖q‖ < 1) (e : Bits) :
    q * pastBase q e = pastBase q (shift 1 e) + digit e 0 := by
  have hd : pastTerm q 0 (shift 1 e) = digit e 0 := by
    simp [pastTerm, digit, shift]
  have hs : ∀ n : ℕ, pastTerm q (n + 1) (shift 1 e) = q * pastTerm q n e := by
    intro n
    unfold pastTerm digit shift
    rw [show -(↑(n + 1) : ℤ) - 1 + 1 = -(n : ℤ) - 1 by omega, pow_succ']
    rw [mul_assoc]
  unfold pastBase
  rw [(summable_pastTerm hq (shift 1 e)).tsum_eq_zero_add, hd]
  simp_rw [hs]
  rw [(summable_pastTerm hq e).tsum_mul_left]
  ring

private theorem pastBase_prev {q : ℚ_[3]} (hq : ‖q‖ < 1) (e : Bits) :
    q * pastBase q (shift (-1) e) = pastBase q e + digit e (-1) := by
  have h : shift 1 (shift (-1) e) = e := by
    funext i
    simp [shift]
  simpa only [h, show digit (shift (-1) e) 0 = digit e (-1) by simp [digit, shift]]
    using pastBase_shift hq (shift (-1) e)

/-- Stripping a unit digit gives both its value and equality of the tails. -/
theorem pastBase_step {q : ℚ_[3]} (hq : ‖q‖ < 1) (hn : q ≠ 0) {e f : Bits}
    (h : pastBase q e = pastBase q f) :
    e (-1) = f (-1) ∧ pastBase q (shift (-1) e) = pastBase q (shift (-1) f) := by
  have H := pastBase_prev hq e
  have K := pastBase_prev hq f
  rw [h] at H
  have he : (digit e (-1) : ℚ_[3]) - digit f (-1) =
      q * (pastBase q (shift (-1) e) - pastBase q (shift (-1) f)) := by
    rw [mul_sub, H, K]
    ring
  have hlt : ‖(digit e (-1) : ℚ_[3]) - digit f (-1)‖ < 1 := by
    rw [he, norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) hq
    rw [sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le (norm_pastBase_le hq _) ?_)
    rw [norm_neg]
    exact norm_pastBase_le hq _
  have hb : e (-1) = f (-1) := by
    cases he' : e (-1) <;> cases hf' : f (-1) <;> try rfl
    all_goals simp [digit, he', hf'] at hlt
  refine ⟨hb, mul_left_cancel₀ hn ?_⟩
  rw [H, K]
  simp [digit, hb]

theorem pastBase_inj {q : ℚ_[3]} (hq : ‖q‖ < 1) (hn : q ≠ 0)
    {e f : Bits} (h : pastBase q e = pastBase q f) : ∀ i : ℤ, i < 0 → e i = f i := by
  intro i hi
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) - 1 := ⟨(-i - 1).toNat, by omega⟩
  clear hi
  induction n generalizing e f with
  | zero => simpa using (pastBase_step hq hn h).1
  | succ n ih =>
    have H := ih (pastBase_step hq hn h).2
    unfold shift at H
    rw [show -(↑(n + 1) : ℤ) - 1 = -(n : ℤ) - 1 + (-1) by omega]
    exact H

theorem pastBase_eq_of_agree (q : ℚ_[3]) {e f : Bits}
    (h : ∀ i : ℤ, i < 0 → e i = f i) : pastBase q e = pastBase q f := by
  unfold pastBase
  congr 1
  apply tsum_congr
  intro n
  simp only [pastTerm, digit, h _ (show -(n : ℤ) - 1 < 0 by omega)]

def past : Bits → ℚ_[3] := pastBase 3

theorem norm_three_lt_one : ‖(3 : ℚ_[3])‖ < 1 := by
  simpa using (Padic.norm_p_lt_one (p := 3))

theorem continuous_past : Continuous past := continuous_pastBase norm_three_lt_one

theorem norm_past_le (e : Bits) : ‖past e‖ ≤ 1 :=
  norm_pastBase_le norm_three_lt_one e

theorem past_shift (e : Bits) : 3 * past e = past (shift 1 e) + digit e 0 :=
  pastBase_shift norm_three_lt_one e

theorem past_inj {e f : Bits} (h : past e = past f) : ∀ i : ℤ, i < 0 → e i = f i :=
  pastBase_inj norm_three_lt_one (by norm_num) h

theorem past_eq_of_agree {e f : Bits} (h : ∀ i : ℤ, i < 0 → e i = f i) :
    past e = past f := pastBase_eq_of_agree 3 h

/-- The diagonal copy of ℤ[1/3] meets the product of the open real unit ball
and the closed 3-adic unit ball only at zero. -/
theorem lattice_gap (a : ℤ) (n : ℕ) (hr : |(a : ℝ) / 3 ^ n| < 1)
    (hp : ‖(a : ℚ_[3]) / 3 ^ n‖ ≤ 1) : a = 0 := by
  have hpos : 0 < ‖(3 : ℚ_[3]) ^ n‖ := norm_pos_iff.mpr (pow_ne_zero _ (by norm_num))
  rw [norm_div, div_le_one hpos] at hp
  have hdiv : ((3 : ℤ) ^ n) ∣ a := by
    have h' := (Padic.norm_int_le_pow_iff_dvd (p := 3) a n).mp
    rw [← Padic.norm_p_pow] at h'
    norm_num at h'
    rw [norm_pow] at hp
    exact h' hp
  obtain ⟨b, rfl⟩ := hdiv
  push_cast at hr
  rw [mul_div_cancel_left₀ _ (by positivity : (3 : ℝ) ^ n ≠ 0)] at hr
  have hbi : |b| < (1 : ℤ) := by exact_mod_cast hr
  rw [abs_lt] at hbi
  have : b = 0 := by omega
  simp [this]

end BinaryShift
