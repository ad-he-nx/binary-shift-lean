module

public import BinaryShift.KS
public import BinaryShift.Approx

@[expose] public section


/-! Compact translations add no entropy. -/
noncomputable section
namespace BinaryShift.Entropy
open MeasureTheory Filter

variable {X Y : Type}
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y] [CompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] {T : X → X}

theorem Bound.add_rotation {h : ℝ} (hb : Bound μ T h)
    (ht : MeasurePreserving T μ μ) (y : Y) : Bound (μ.prod ν) (skew T y) h := by
  intro α _ _ _ f hf ε he
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,hc⟩ := correction_entropy (α := α) (μ := μ.prod ν) _ he'
  obtain ⟨m,p,q,hp,hq,hd⟩ := uniform_approx μ ν f hf δ hδ
  have hevent : ∀ᶠ n : ℕ in atTop, H ν q ≤ (n : ℝ) * (ε / 3) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (H ν q / (ε / 3)))] with n hn
    exact (div_le_iff₀ he').mp hn
  filter_upwards [hevent, hb _ p hp _ he'] with n hn hb'
  apply (record_bound ht y hf hp hq hc hd n).trans
  linarith

theorem ks_rotation_product (ht : MeasurePreserving T μ μ) (y : Y) :
    ks (μ.prod ν) (skew T y) = ks μ T := by
  apply le_antisymm
  · exact ks_mono fun _ hb => hb.add_rotation ν ht y
  · exact ks_factor measurePreserving_fst ht.measurable (fun _ => rfl)

end BinaryShift.Entropy
