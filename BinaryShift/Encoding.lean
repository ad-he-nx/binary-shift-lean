module

public import BinaryShift.Errors
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! A record of a finite observation of a product with a compact rotation
can be recovered from a record on the base, one initial label of the
rotation, and a string of rare corrections. -/
noncomputable section
namespace BinaryShift.Entropy
open MeasureTheory Set

variable {X Y α β γ : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [Fintype γ] [MeasurableSingletonClass γ]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Group Y] [MeasurableMul₂ Y]

def skew (T : X → X) (y : Y) (z : X × Y) := (T z.1, y * z.2)

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableMul₂ Y] in
theorem skew_iter (T : X → X) (y : Y) (n : ℕ) (z : X × Y) :
    (skew T y)^[n] z = (T^[n] z.1, y ^ n * z.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', pow_succ',
      mul_assoc]
    rfl

theorem finite_encoding {T : X → X} (ht : MeasurePreserving T μ μ) (y : Y)
    {f : X × Y → α} (hf : Measurable f)
    {p : X → β} {q : Y → γ} (hp : Measurable p) (hq : Measurable q)
    {ε δ : ℝ} (hc : ∀ (u v : X × Y → α), Measurable u → Measurable v →
      (μ.prod ν).real {z | u z ≠ v z} < δ → H (μ.prod ν) (correction u v) ≤ ε)
    (hd : ∀ a : Y, ∃ d : β × γ → α, (μ.prod ν).real
      {z | f (z.1, a * z.2) ≠ d (p z.1, q z.2)} < δ) (n : ℕ) :
    ∃ e : X × Y → Fin n → α ⊕ Unit, Measurable e ∧
      (∀ i, H (μ.prod ν) (fun z => e z i) ≤ ε) ∧
      ∀ z z' : X × Y, names T p n z.1 = names T p n z'.1 →
        q z.2 = q z'.2 → e z = e z' →
        names (skew T y) f n z = names (skew T y) f n z' := by
  choose d hd' using hd
  let R (i : Fin n) : X × Y → X × Y := Prod.map (T^[i.val]) id
  have hr (i) : MeasurePreserving (R i) (μ.prod ν) (μ.prod ν) :=
    (ht.iterate i.val).prod (MeasurePreserving.id ν)
  let A (a : Y) (z : X × Y) := f (z.1, a * z.2)
  let B (a : Y) (z : X × Y) := d a (p z.1, q z.2)
  have ha (a) : Measurable (A a) :=
    hf.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd))
  have hb (a) : Measurable (B a) :=
    (measurable_of_finite (d a)).comp
      ((hp.comp measurable_fst).prodMk (hq.comp measurable_snd))
  let u := fun i : Fin n => A (y ^ i.val) ∘ R i
  let v := fun i : Fin n => B (y ^ i.val) ∘ R i
  have hu (i) : Measurable (u i) := (ha _).comp (hr i).measurable
  have hv (i) : Measurable (v i) := (hb _).comp (hr i).measurable
  refine ⟨fun z i => correction (u i) (v i) z,
    Measurable.of_eval (fun i => measurable_correction (hu i) (hv i)), ?_, ?_⟩
  · intro i
    apply hc _ _ (hu i) (hv i)
    let a := y ^ i.val
    have hm : MeasurableSet {z | A a z ≠ B a z} :=
      ((ha a).prodMk (hb a)) (toFinite (diagonal α)ᶜ).measurableSet
    exact ((hr i).measureReal_preimage hm.nullMeasurableSet).trans_lt (hd' a)
  · intro z z' he hq' herr
    funext i
    simp only [names, skew_iter]
    apply corrected (congrFun herr i)
    exact congrArg (d (y ^ i.val)) (Prod.ext (congrFun he i) hq')

end BinaryShift.Entropy
