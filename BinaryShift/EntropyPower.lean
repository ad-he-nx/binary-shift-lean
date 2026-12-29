module

public import BinaryShift.Shannon
public import BinaryShift.EntropyDefs
public import BinaryShift.Laws
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
# Entropy under all integer powers of the shift

A length-`n` name for a positive power is read by sampling a longer
ordinary name. The converse packs consecutive symbols into a single
finite observable, losing at most one block at the boundary. Reversal
uses stationarity to rebase the observation window.
-/

open Filter MeasureTheory
noncomputable section
namespace BinaryShift.Entropy

section Names

variable {X α : Type} {T : X → X} {f : X → α} {x y : X}

private theorem sampled_name {k : ℕ} (hk : 0 < k) (n : ℕ)
    (h : names T f (k * n) x = names T f (k * n) y) :
    names (T^[k]) f n x = names (T^[k]) f n y := by
  funext i
  have he := congrFun h ⟨k * i.val, Nat.mul_lt_mul_of_pos_left i.isLt hk⟩
  simpa only [names, Function.iterate_mul] using he

private theorem packed_name {k : ℕ} (hk : 0 < k) (n : ℕ)
    (h : names (T^[k]) (names T f k) (n / k + 1) x =
      names (T^[k]) (names T f k) (n / k + 1) y) :
    names T f n x = names T f n y := by
  funext i
  have hdiv : i.val / k < n / k + 1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  have he := congrFun (congrFun h ⟨i.val / k, hdiv⟩) ⟨i.val % k, Nat.mod_lt _ hk⟩
  simpa only [names, ← Function.iterate_mul, ← Function.iterate_add_apply,
    Nat.mod_add_div] using he

private theorem iterate_shift (m : ℤ) (n : ℕ) :
    (shift m)^[n] = shift ((n : ℤ) * m) := by
  induction n with
  | zero => ext x i; simp
  | succ n ih =>
    funext x
    rw [Function.iterate_succ_apply, ih, Nat.cast_succ, add_mul, one_mul, shift_add]

private theorem reversed_name {f : Bits → α} (m : ℤ) (n : ℕ) {x y : Bits}
    (h : names (shift m) f n (shift (-((n : ℤ) - 1) * m) x) =
      names (shift m) f n (shift (-((n : ℤ) - 1) * m) y)) :
    names (shift (-m)) f n x = names (shift (-m)) f n y := by
  funext i
  have he := congrFun h i.rev
  have hi : (i.rev.val : ℤ) = n - 1 - (i.val : ℤ) := by
    rw [Fin.val_rev]
    omega
  have hp : (i.rev.val : ℤ) * m + -((n : ℤ) - 1) * m = i.val * -m := by rw [hi]; ring
  simpa only [names, iterate_shift, ← shift_add, hp] using he

end Names

private theorem absorb_last_block (k : ℕ) {h ε : ℝ} (hh : 0 ≤ h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n / k + 1 : ℕ) : ℝ) * ((k : ℝ) * h + ε / 2) ≤
      (n : ℝ) * (h + ε) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (((k : ℝ) * h + ε / 2) / (ε / 2))] with n hn
  have hn' := (div_le_iff₀ (half_pos he)).mp hn
  have hd : ((n / k : ℕ) : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n k
  have hs : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n k
  rw [Nat.cast_add, Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_right hd hh, mul_le_mul_of_nonneg_right hs he.le]

section Bounds

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Every measurable transformation obeys the positive power rule for
the finite-name bounds. The stationarity assumption is only needed below
to pass to inverse time. -/
theorem iterate_bound {T : X → X} (ht : Measurable T) (k : ℕ) (hk : 0 < k)
    (h : ℝ) (hh : 0 ≤ h) :
    Bound μ (T^[k]) (k * h) ↔ Bound μ T h := by
  constructor
  · intro hb α _ _ _ f hf ε he
    have hu := hb (Fin k → α) (names T f k) (measurable_names ht hf k)
      (ε / 2) (half_pos he)
    have hlim : Tendsto (fun n : ℕ => n / k + 1) atTop atTop := by
      refine tendsto_atTop.2 fun N => ?_
      filter_upwards [eventually_ge_atTop (N * k)] with n hn
      exact ((Nat.le_div_iff_mul_le hk).mpr hn).trans (Nat.le_succ _)
    filter_upwards [hlim.eventually hu, absorb_last_block k hh he] with n hn hn'
    refine le_trans ?_ (hn.trans hn')
    exact H_mono (measurable_names ht hf n)
      (measurable_names (ht.iterate k) (measurable_names ht hf k) (n / k + 1))
      (fun _ _ => packed_name hk n)
  · intro hb α _ _ _ f hf ε he
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hlim : Tendsto (fun n : ℕ => k * n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
    filter_upwards [hlim.eventually (hb α f hf (ε / k) (div_pos he hk'))] with n hn
    refine le_trans (H_mono (measurable_names (ht.iterate k) hf n)
      (measurable_names ht hf (k * n)) (fun _ _ => sampled_name hk n)) (hn.trans ?_)
    rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)

/-- Repeating the same observation at every time costs a bounded total
amount of information, independently of the name length. -/
theorem bound_identity (μ : Measure X) [IsProbabilityMeasure μ] : Bound μ id 0 := by
  intro α _ _ _ f hf ε he
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (H μ f / ε)] with n hn
  rw [zero_add]
  refine le_trans (H_mono (measurable_names measurable_id hf n) hf ?_)
    ((div_le_iff₀ he).mp hn)
  intro x y heq
  funext i
  simp [names, heq]

end Bounds

variable {η : Measure Bits} [IsProbabilityMeasure η]

private theorem bound_time_reverse (hi : MeasurePreserving (shift 1) η η)
    (m : ℤ) {r : ℝ} (hb : Bound η (shift m) r) :
    Bound η (shift (-m)) r := by
  intro α _ _ _ f hf ε he
  filter_upwards [hb α f hf ε he] with n hn
  have hpres := measurePreserving_shift hi (-((n : ℤ) - 1) * m)
  have hn' := measurable_names (continuous_shift m).measurable hf n
  refine le_trans ?_ hn
  rw [← H_comp hn' hpres]
  exact H_mono (measurable_names (continuous_shift (-m)).measurable hf n)
    (hn'.comp hpres.measurable) (fun _ _ => reversed_name m n)

theorem bound_neg_shift (hi : MeasurePreserving (shift 1) η η) (m : ℤ) (r : ℝ) :
    Bound η (shift (-m)) r ↔ Bound η (shift m) r := by
  refine ⟨fun h => ?_, bound_time_reverse hi m⟩
  simpa only [neg_neg] using bound_time_reverse hi (-m) h

/-- The directional entropy multiplier for every nonzero integer power. -/
theorem shift_power (hi : MeasurePreserving (shift 1) η η)
    (m : ℤ) (hm : m ≠ 0) (h : ℝ) (hh : 0 ≤ h) :
    Bound η (shift m) (m.natAbs * h) ↔ Bound η (shift 1) h := by
  have pos (k : ℕ) (hk : 0 < k) :
      Bound η (shift k) (k * h) ↔ Bound η (shift 1) h := by
    simpa only [iterate_shift, mul_one] using iterate_bound (μ := η) hi.measurable k hk h hh
  cases m with
  | ofNat k => exact pos k (Nat.pos_of_ne_zero (by rintro rfl; exact hm rfl))
  | negSucc k =>
    rw [Int.negSucc_eq, bound_neg_shift hi, Int.natAbs_neg,
      ← Nat.cast_succ, Int.natAbs_natCast]
    exact pos _ (Nat.succ_pos k)

theorem bound_shift_zero (η : Measure Bits) [IsProbabilityMeasure η] :
    Bound η (shift 0) 0 := by
  rw [show shift 0 = id from funext shift_zero]
  exact bound_identity η

end BinaryShift.Entropy
