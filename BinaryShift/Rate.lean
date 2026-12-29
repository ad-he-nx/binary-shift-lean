module

public import BinaryShift.Encoding
public import BinaryShift.Shannon

@[expose] public section


/-! Entropy rates pass to factors and adding a compact translation
does not increase a rate bound. -/
noncomputable section
namespace BinaryShift.Entropy
open MeasureTheory Set Filter

variable {X Y α β γ : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [Fintype γ] [MeasurableSingletonClass γ]
    {μ : Measure X} {ν : Measure Y} {h : ℝ} {T : X → X}

theorem Bound.factor {S : Y → Y} {π : X → Y} (hb : Bound μ T h)
    (hp : MeasurePreserving π μ ν) (hs : Measurable S) (he : Function.Semiconj π T S) :
    Bound ν S h := by
  intro α _ _ _ f hf ε hε
  filter_upwards [hb α (f ∘ π) (hf.comp hp.measurable) ε hε] with n hn
  have heq : names T (f ∘ π) n = names S f n ∘ π := by
    funext x i
    exact congrArg f (he.iterate_right i.val x)
  rwa [heq, H_comp (measurable_names hs hf n) hp] at hn

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [Group Y] [MeasurableMul₂ Y]

theorem record_bound (ht : MeasurePreserving T μ μ) (y : Y)
    {f : X × Y → α} (hf : Measurable f)
    {p : X → β} {q : Y → γ} (hp : Measurable p) (hq : Measurable q)
    {ε δ : ℝ} (hc : ∀ (u v : X × Y → α), Measurable u → Measurable v →
      (μ.prod ν).real {z | u z ≠ v z} < δ → H (μ.prod ν) (correction u v) ≤ ε)
    (hd : ∀ a : Y, ∃ d : β × γ → α, (μ.prod ν).real
      {z | f (z.1, a * z.2) ≠ d (p z.1, q z.2)} < δ) (n : ℕ) :
    H (μ.prod ν) (names (skew T y) f n) ≤ H μ (names T p n) + H ν q + n * ε := by
  obtain ⟨e,he,he',hr⟩ := finite_encoding ht y hf hp hq hc hd n
  have hu : H (μ.prod ν) e ≤ n * ε := by
    refine (H_tuple he).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he' i)
  have ht' : Measurable (skew T y) :=
    (ht.measurable.comp measurable_fst).prodMk (measurable_const.mul measurable_snd)
  let A := names T p n ∘ (Prod.fst : X × Y → X)
  let B := q ∘ (Prod.snd : X × Y → Y)
  have ha : Measurable A := (measurable_names ht.measurable hp n).comp measurable_fst
  have hb : Measurable B := hq.comp measurable_snd
  have heq : ∀ z z', ((A z,B z),e z) = ((A z',B z'),e z') →
      names (skew T y) f n z = names (skew T y) f n z' := by
    intro z z' hz
    obtain ⟨h,h'⟩ := Prod.mk.inj hz
    exact hr z z' (Prod.mk.inj h).1 (Prod.mk.inj h).2 h'
  refine (H_mono (measurable_names ht' hf n) ((ha.prodMk hb).prodMk he) heq).trans ?_
  refine (H_pair (ha.prodMk hb) he).trans (add_le_add ((H_pair ha hb).trans ?_) hu)
  unfold A B
  rw [H_comp (measurable_names ht.measurable hp n) measurePreserving_fst,
    H_comp hq measurePreserving_snd]

end BinaryShift.Entropy
