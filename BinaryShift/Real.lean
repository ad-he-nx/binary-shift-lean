module

public import BinaryShift.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# The real half of the two-place code

The same estimates work for the cycle construction (base 3) and the central
construction (base 9). The proof of nullity uses the two contracted copies
of the range, without any restriction to finite or periodic words.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace BinaryShift

/-- The nonnegative-index digits, starting at place `b⁻¹`. -/
def futureAt (b : ℝ) (e : Bits) : ℝ :=
  ∑' n : ℕ, (digit e n : ℝ) * (1 / b) ^ (n + 1)

section Base
variable {b : ℝ}

private theorem geometric_places (hb : 2 < b) :
    Summable fun n : ℕ => (1 / b) ^ (n + 1) := by
  have hp : 0 < b := by linarith
  have h := summable_geometric_of_lt_one (show 0 ≤ 1 / b by positivity)
    ((div_lt_one hp).2 (by linarith))
  simp only [pow_succ]
  exact h.mul_right _

private theorem future_term_le (hb : 2 < b) (e : Bits) (n : ℕ) :
    (digit e n : ℝ) * (1 / b) ^ (n + 1) ≤ (1 / b) ^ (n + 1) := by
  have hp : 0 < b := by linarith
  cases h : e n <;> simp [digit, h] 
  positivity

theorem summable_futureAt (hb : 2 < b) (e : Bits) :
    Summable fun n : ℕ => (digit e n : ℝ) * (1 / b) ^ (n + 1) := by
  have hp : 0 < b := by linarith
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (future_term_le hb e) (geometric_places hb)

theorem continuous_futureAt (hb : 2 < b) : Continuous (futureAt b) := by
  have hp : 0 < b := by linarith
  unfold futureAt
  refine continuous_tsum (f := fun (n : ℕ) (e : Bits) =>
    (digit e n : ℝ) * (1 / b) ^ (n + 1)) ?_ (geometric_places hb) ?_
  · intro n
    have hc : Continuous (fun d : Bool => ((if d then 1 else 0 : ℕ) : ℝ)) :=
      continuous_of_discreteTopology
    exact (hc.comp (continuous_apply (A := fun _ : ℤ => Bool) (n : ℤ))).mul
      continuous_const
  · intro n e
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact future_term_le hb e n

theorem futureAt_nonneg (hb : 2 < b) (e : Bits) : 0 ≤ futureAt b e := by
  have hp : 0 < b := by linarith
  exact tsum_nonneg fun _ => by positivity

theorem futureAt_le (hb : 2 < b) (e : Bits) : futureAt b e ≤ 1 / (b - 1) := by
  have hp : 0 < b := by linarith
  have hlt : 1 / b < 1 := (div_lt_one hp).2 (by linarith)
  have hn : 1 - 1 / b ≠ 0 := by linarith
  have hs : b - 1 ≠ 0 := by linarith
  refine ((summable_futureAt hb e).tsum_le_tsum (future_term_le hb e)
    (geometric_places hb)).trans_eq ?_
  simp only [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hlt]
  field_simp

/-- Multiplication by the base removes one real digit. -/
theorem futureAt_shift (hb : 2 < b) (e : Bits) :
    b * futureAt b e = futureAt b (shift 1 e) + digit e 0 := by
  have hp : 0 < b := by linarith
  unfold futureAt
  rw [(summable_futureAt hb e).tsum_eq_zero_add, mul_add, add_comm, ← tsum_mul_left]
  congr 1
  · apply tsum_congr
    intro n
    simp only [Nat.cast_add, Nat.cast_one, digit, shift_apply]
    rw [pow_succ _ (n + 1)]
    field_simp <;> rfl
  · simp only [Nat.cast_zero, zero_add, pow_one]
    field_simp

private theorem futureAt_head (hb : 2 < b) {e f : Bits} (h : futureAt b e = futureAt b f) :
    e 0 = f 0 ∧ futureAt b (shift 1 e) = futureAt b (shift 1 f) := by
  have hcarry : b * futureAt b e = b * futureAt b f := congrArg (b * ·) h
  rw [futureAt_shift hb, futureAt_shift hb] at hcarry
  have ht : 1 / (b - 1) < 1 := (div_lt_one (by linarith : 0 < b - 1)).2 (by linarith)
  have h0 : e 0 = f 0 := by
    cases he : e 0 <;> cases hf : f 0 <;> try rfl
    all_goals
      simp [digit, he, hf] at hcarry
      linarith [futureAt_nonneg hb (shift 1 e), futureAt_le hb (shift 1 e),
        futureAt_nonneg hb (shift 1 f), futureAt_le hb (shift 1 f)]
  have hd : digit e 0 = digit f 0 := by simp [digit, h0]
  rw [hd] at hcarry
  exact ⟨h0, add_right_cancel hcarry⟩

/-- Equality of real coordinates is precisely equality of all future digits. -/
theorem futureAt_eq_iff (hb : 2 < b) {e f : Bits} :
    futureAt b e = futureAt b f ↔ ∀ n : ℕ, e (n : ℤ) = f (n : ℤ) := by
  constructor
  · intro h n
    induction n generalizing e f with
    | zero => simpa using (futureAt_head hb h).1
    | succ n ih => simpa using ih (futureAt_head hb h).2
  · intro h
    apply tsum_congr
    intro n
    simp [digit, h n]

theorem isCompact_range_futureAt (hb : 2 < b) : IsCompact (range (futureAt b)) :=
  isCompact_range (continuous_futureAt hb)

/-- For the range `S` we have `b S ⊆ S ∪ (1 + S)`, so its finite volume
is at most `2/b` times itself. -/
theorem volume_range_futureAt (hb : 2 < b) : volume (range (futureAt b)) = 0 := by
  let S := range (futureAt b)
  have hp : 0 < b := by linarith
  have hsub : S ⊆ (b * ·) ⁻¹' (S ∪ ((-1 : ℝ) + ·) ⁻¹' S) := by
    rintro _ ⟨e, rfl⟩
    change b * futureAt b e ∈ S ∪ ((-1 : ℝ) + ·) ⁻¹' S
    rw [futureAt_shift hb]
    have hm : futureAt b (shift 1 e) ∈ S := mem_range_self _
    cases he : e 0
    · exact Or.inl (by simpa [digit, he] using hm)
    · apply Or.inr
      rw [mem_preimage]
      simp only [digit, he, ↓reduceIte, Nat.cast_one]
      convert hm using 1
      ring
  have hu : volume (S ∪ ((-1 : ℝ) + ·) ⁻¹' S) ≤ volume S + volume S := by
    simpa only [measure_preimage_add] using
      (measure_union_le (μ := volume) S (((-1 : ℝ) + ·) ⁻¹' S))
  have hle : volume S ≤ ENNReal.ofReal (b⁻¹ + b⁻¹) * volume S := by
    apply (measure_mono hsub).trans
    rw [Real.volume_preimage_mul_left hp.ne', abs_of_pos (inv_pos.mpr hp),
      ENNReal.ofReal_add (by positivity) (by positivity), add_mul, ← mul_add]
    exact mul_le_mul_right hu _
  have lt : ENNReal.ofReal (b⁻¹ + b⁻¹) < 1 := by
    rw [ENNReal.ofReal_lt_one, ← one_div, ← add_div]
    exact (div_lt_one hp).2 (by linarith)
  have hfin : volume S ≠ ∞ := (isCompact_range_futureAt hb).measure_lt_top.ne
  by_contra hn
  have hlt := ENNReal.mul_lt_mul_left hn hfin lt
  rw [one_mul] at hlt
  exact hlt.not_ge hle

end Base

/-- The ternary coordinate used in Theorem 2. -/
def future : Bits → ℝ := futureAt 3

@[fun_prop] theorem continuous_future : Continuous future :=
  continuous_futureAt (by norm_num : (2 : ℝ) < 3)

theorem future_nonneg (e : Bits) : 0 ≤ future e :=
  futureAt_nonneg (by norm_num : (2 : ℝ) < 3) e

theorem future_le (e : Bits) : future e ≤ 1 / 2 := by
  unfold future
  convert futureAt_le (by norm_num : (2 : ℝ) < 3) e using 1
  norm_num

theorem future_shift (e : Bits) : 3 * future e = future (shift 1 e) + digit e 0 :=
  futureAt_shift (by norm_num : (2 : ℝ) < 3) e

theorem future_eq_iff {e f : Bits} :
    future e = future f ↔ ∀ n : ℕ, e (n : ℤ) = f (n : ℤ) :=
  futureAt_eq_iff (by norm_num : (2 : ℝ) < 3)

theorem volume_range_future : volume (range future) = 0 :=
  volume_range_futureAt (by norm_num : (2 : ℝ) < 3)

end BinaryShift
