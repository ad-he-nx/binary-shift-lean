module

public import BinaryShift.Strict
public import Mathlib.GroupTheory.Index

@[expose] public section


/-!
For a uniquely ergodic action, averaging a probability invariant under a
finite-index subgroup over the cosets gives the unique invariant law.
A restriction to a piece is unique if all translates of the piece are
equal or disjoint and every element stabilizing it preserves the probability.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set Filter
open scoped ENNReal

variable {A X : Type} [CommGroup A] [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : A → X → X} {μ : Measure X}

/-- Averaging translates over cosets recovers the full invariant law. -/
theorem finite_index_average (h : StrictLaw T μ)
    (h1 : ∀ x, T 1 x = x) (hm : ∀ a b x, T (a*b) x = T a (T b x))
    (H : Subgroup A) [Fintype (A ⧸ H)] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : μ.support ∈ ae ρ)
    (hr : ∀ a : H, MeasurePreserving (T a.val) ρ ρ) :
    μ = (Fintype.card (A ⧸ H) : ℝ≥0∞)⁻¹ •
      Measure.sum (fun q : A ⧸ H => ρ.map (T q.out)) ∧
    ρ.map (T (1 : A ⧸ H).out) = ρ := by
  let M (q : A ⧸ H) := ρ.map (T q.out)
  have he (a : A) : M (a : A ⧸ H) = ρ.map (T a) := by
    obtain ⟨b,hb⟩ := QuotientGroup.mk_out_eq_mul H a
    unfold M
    rw [hb, show T (a * b.val) = T a ∘ T b.val from funext (hm _ _),
      ← Measure.map_map (h.invariant a).measurable (hr b).measurable, (hr b).map_eq]
  have hM (a : A) (q : A ⧸ H) : (M q).map (T a) = M ((a : A ⧸ H) * q) := by
    have hu := he (a * q.out)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at hu
    rw [hu, show T (a * q.out) = T a ∘ T q.out from funext (hm _ _),
      ← Measure.map_map (h.invariant a).measurable (h.invariant q.out).measurable]
  let c : ℝ≥0∞ := (Fintype.card (A ⧸ H) : ℝ≥0∞)⁻¹
  have hc : IsProbabilityMeasure (c • Measure.sum M) := by
    constructor
    have hmass (q : A ⧸ H) : M q univ = 1 := by
      unfold M
      rw [Measure.map_apply (h.invariant q.out).measurable MeasurableSet.univ]
      simp
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [hmass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (Fintype.card_ne_zero (α := A ⧸ H))) (ENNReal.natCast_ne_top _)
  have hs : μ.support ∈ ae (c • Measure.sum M) := by
    have hzero (q : A ⧸ H) : M q μ.supportᶜ = 0 := by
      unfold M
      rw [Measure.map_apply (h.invariant q.out).measurable
        Measure.isClosed_support.measurableSet.compl]
      exact measure_mono_null (show T q.out ⁻¹' μ.supportᶜ ⊆ μ.supportᶜ from fun _ hx hs => hx (h.mapsTo _ hs)) (mem_ae_iff.mp hρ)
    rw [mem_ae_iff, smul_apply, Measure.sum_apply_of_countable]
    simp [hzero]
  constructor
  · symm
    refine h.unique _ hc hs (fun a => ⟨(h.invariant a).measurable, ?_⟩)
    rw [Measure.map_smul _ (h.invariant a).measurable.aemeasurable, Measure.map_sum (h.invariant a).measurable.aemeasurable]
    apply congrArg (fun m : Measure X => c • m)
    rw [Measure.sum_fintype, Measure.sum_fintype]
    change ∑ i, (M i).map (T a) = ∑ i, M i
    simp only [hM]
    exact Equiv.sum_comp (Equiv.mulLeft (a : A ⧸ H)) M
  · have hh := he 1
    rw [QuotientGroup.mk_one, show T 1 = id from funext h1, Measure.map_id] at hh
    exact hh

/-- The probability being averaged occurs among the translates, so it
is absolutely continuous with respect to the full invariant law. -/
theorem finite_index_ac (h : StrictLaw T μ)
    (h1 : ∀ x, T 1 x = x) (hm : ∀ a b x, T (a*b) x = T a (T b x))
    (H : Subgroup A) [H.FiniteIndex] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : μ.support ∈ ae ρ)
    (hr : ∀ a : H, MeasurePreserving (T a.val) ρ ρ) : ρ ≪ μ := by
  letI := Fintype.ofFinite (A ⧸ H)
  obtain ⟨he,hid⟩ := finite_index_average h h1 hm H ρ hρ hr
  intro S hS
  rw [he, smul_apply, smul_eq_mul, Measure.sum_apply_of_countable,
    tsum_fintype] at hS
  have hz := (mul_eq_zero.mp hS).resolve_left
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp hz
    (1 : A ⧸ H) (Finset.mem_univ _)
  rwa [hid] at hs

variable [IsProbabilityMeasure μ]

/-- A translate either gives the piece zero mass or agrees with ρ on
that piece. The normalized restriction is therefore forced, even when
the stabilizer of the piece is strictly larger than H. -/
theorem restrict_unique (h : StrictLaw T μ)
    (h1 : ∀ x, T 1 x = x) (hm : ∀ a b x, T (a*b) x = T a (T b x))
    (H : Subgroup A) [H.FiniteIndex] {E : Set X} (he : MeasurableSet E)
    (hp : μ E ≠ 0) (hs : E ⊆ μ.support)
    (hd : ∀ a : A, (T a ⁻¹' E = E) ∨ Disjoint (T a ⁻¹' E) E)
    (ρ : Measure X) [IsProbabilityMeasure ρ] (hρ : E ∈ ae ρ)
    (hr : ∀ a : H, MeasurePreserving (T a.val) ρ ρ)
    (hextra : ∀ a : A, T a ⁻¹' E = E → ρ.map (T a) = ρ) :
    ρ = (μ E)⁻¹ • μ.restrict E := by
  letI := Fintype.ofFinite (A ⧸ H)
  have hc : μ.support ∈ ae ρ := mem_of_superset hρ hs
  obtain ⟨hmass,_⟩ := finite_index_average h h1 hm H ρ hc hr
  apply Measure.ext
  intro S hS
  have hpart (a : A) :
      ρ.map (T a) (S ∩ E) = ρ.map (T a) E * ρ S := by
    rcases hd a with ha | ha
    · have hfull : ρ E = 1 := (prob_compl_eq_zero_iff he).mp (mem_ae_iff.mp hρ)
      rw [hextra a ha, hfull, one_mul, ← Measure.restrict_apply hS,
        Measure.restrict_eq_self_of_ae_mem hρ]
    · have hz : ρ.map (T a) E = 0 := by
        rw [Measure.map_apply (h.invariant a).measurable he]
        exact measure_mono_null ha.subset_compl_right (mem_ae_iff.mp hρ)
      rw [measure_mono_null inter_subset_right hz, hz, zero_mul]
  have hnorm : μ (S ∩ E) = μ E * ρ S := by
    rw [hmass, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.sum_apply_of_countable, Measure.sum_apply_of_countable,
      tsum_fintype, tsum_fintype, mul_assoc, Finset.sum_mul]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun q _ => hpart q.out)
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS, hnorm,
    ← mul_assoc, ENNReal.inv_mul_cancel hp (measure_ne_top μ _), one_mul]

end BinaryShift
