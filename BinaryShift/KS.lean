module

public import BinaryShift.Rate
public import BinaryShift.EntropyPower

@[expose] public section


/-! # The value of Kolmogorov–Sinai entropy

Take the least nonnegative common upper bound on the rates of *all*
finite measurable partitions. An empty set of finite upper bounds gives
infinity. Entropies are in nats. -/
noncomputable section
namespace BinaryShift.Entropy
open MeasureTheory Filter
open scoped ENNReal

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → X} {S : Y → Y}

def ks (μ : Measure X) (T : X → X) : ℝ≥0∞ :=
  ⨅ b : {h : ℝ // 0 ≤ h ∧ Bound μ T h}, ENNReal.ofReal b.val

theorem ks_le {h : ℝ} (hh : 0 ≤ h) (hb : Bound μ T h) : ks μ T ≤ ENNReal.ofReal h :=
  iInf_le (fun b : {h : ℝ // 0 ≤ h ∧ Bound μ T h} => ENNReal.ofReal b.val) ⟨h,hh,hb⟩

theorem ks_eq_zero (hb : Bound μ T 0) : ks μ T = 0 := by
  simpa using ks_le le_rfl hb

theorem ks_mono (h : ∀ b : ℝ, Bound μ T b → Bound ν S b) : ks ν S ≤ ks μ T :=
  le_iInf fun b => ks_le b.property.1 (h _ b.property.2)

theorem ks_factor {π : X → Y} (hp : MeasurePreserving π μ ν)
    (hs : Measurable S) (he : Function.Semiconj π T S) : ks ν S ≤ ks μ T :=
  ks_mono fun _ hb => hb.factor hp hs he

theorem ks_shift {η : Measure Bits} [IsProbabilityMeasure η]
    (hi : MeasurePreserving (shift 1) η η) (m : ℤ) :
    ks η (shift m) = m.natAbs * ks η (shift 1) := by
  by_cases hm : m = 0
  · subst m
    simp [ks_eq_zero (bound_shift_zero η)]
  have hn := Int.natAbs_pos.mpr hm
  have hn' : 0 < (m.natAbs : ℝ) := by exact_mod_cast hn
  apply le_antisymm
  · unfold ks
    rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hn.ne') (by simp)]
    refine le_iInf fun b => ?_
    have he := (shift_power hi m hm b.val b.property.1).mpr b.property.2
    simpa only [ks, ENNReal.ofReal_mul hn'.le, ENNReal.ofReal_natCast] using ks_le (mul_nonneg hn'.le b.property.1) he
  · refine le_iInf fun b => ?_
    let c := b.val / (m.natAbs : ℝ)
    have hc : 0 ≤ c := div_nonneg b.property.1 hn'.le
    have he : (m.natAbs : ℝ) * c = b.val := mul_div_cancel₀ _ hn'.ne'
    have hb : Bound η (shift 1) c :=
      (shift_power hi m hm c hc).mp (by rw [he]; exact b.property.2)
    apply le_trans (mul_le_mul_right (ks_le hc hb) _)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le, he]

end BinaryShift.Entropy
