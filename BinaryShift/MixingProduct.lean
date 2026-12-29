module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section


/-!
# An ergodic product criterion by recurrence

Suppose a probability-preserving system admits a countable dense family of
events each of which is independent of every sufficiently late translate of
itself. Its product with any ergodic probability-preserving system is ergodic.

For an invariant set A, consider a section Aₓ close to a given event B.
If the same approximation works at a late return of x, independence bounds
the variance of B by twice the approximation error. A countable argument
and approximation then imply that almost every section is null or conull.
-/

namespace BinaryShift

open MeasureTheory Set Function Filter
open scoped symmDiff

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {S : Y → Y}

private theorem estimate_ae (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S ν ν)
    {A : Set (X × Y)} (ha : MeasurableSet A) (hi : Prod.map T S ⁻¹' A = A)
    {B : Set Y} (hb : MeasurableSet B)
    (hind : ∃ N : ℕ, ∀ n > N, ν (B ∩ S^[n] ⁻¹' Bᶜ) = ν B * ν Bᶜ) :
    ∀ᵐ x ∂μ, ν.real B * ν.real Bᶜ ≤ 2 * ν.real ((Prod.mk x ⁻¹' A) ∆ B) := by
  let V := ν.real B * ν.real Bᶜ
  let D := A ∆ (Prod.snd ⁻¹' B)
  have hd : MeasurableSet D := ha.symmDiff (measurable_snd hb)
  let d (x : X) := ν.real (Prod.mk x ⁻¹' D)
  have hm : Measurable d := (measurable_measure_prodMk_left hd).ennreal_toReal
  have he (x : X) : ν.real ((Prod.mk x ⁻¹' A) ∆ B) = d x := by
    unfold d D
    rw [Set.preimage_symmDiff]
    rfl
  simp_rw [he]
  rw [ae_iff]
  simp only [not_le]
  by_contra hn
  obtain ⟨N, hl⟩ := hind
  obtain ⟨n, hn', hp⟩ := ht.conservative.exists_gt_measure_inter_ne_zero
    (measurableSet_lt (measurable_const.mul hm) measurable_const).nullMeasurableSet hn N
  obtain ⟨x, hx, hx'⟩ := nonempty_of_measure_ne_zero hp
  change 2 * d x < V at hx
  change 2 * d (T^[n] x) < V at hx'
  have eq : Prod.map T^[n] S^[n] ⁻¹' A = A := by
    rw [← Prod.map_iterate]
    exact IsFixedPt.preimage_iterate hi n
  have hsub : B ∩ S^[n] ⁻¹' Bᶜ ⊆
      (Prod.mk x ⁻¹' D) ∪ S^[n] ⁻¹' (Prod.mk (T^[n] x) ⁻¹' D) := by
    rintro y ⟨h₁, h₂⟩
    by_cases h : (x,y) ∈ A
    · right
      exact Or.inl ⟨show (x,y) ∈ Prod.map T^[n] S^[n] ⁻¹' A by rwa [eq], h₂⟩
    · left
      exact Or.inr ⟨h₁,h⟩
  have hv : V = ν.real (B ∩ S^[n] ⁻¹' Bᶜ) := by
    simp only [V, measureReal_def, hl n hn', ENNReal.toReal_mul]
  have hle : V ≤ d x + d (T^[n] x) := by
    rw [hv]
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    rw [(hs.iterate n).measureReal_preimage (measurable_prodMk_left hd).nullMeasurableSet]
  linarith

private theorem null_or_conull_of_approx {C : Set (Set Y)} (hc : ν.MeasureDense C)
    {A : Set Y} (ha : MeasurableSet A)
    (h : ∀ B ∈ C, ν.real B * ν.real Bᶜ ≤ 2 * ν.real (A ∆ B)) :
    ν A = 0 ∨ ν Aᶜ = 0 := by
  by_contra! hne
  have hpos : 0 < ν.real A * ν.real Aᶜ :=
    mul_pos (ENNReal.toReal_pos hne.1 (measure_ne_top _ _))
      (ENNReal.toReal_pos hne.2 (measure_ne_top _ _))
  obtain ⟨B,hB,hε⟩ := hc.approx A ha (measure_ne_top _ _) _ (div_pos hpos (by norm_num : (0:ℝ) < 4))
  have hs : ν.real (A ∆ B) < ν.real A * ν.real Aᶜ / 4 :=
    ENNReal.toReal_lt_of_lt_ofReal hε
  have h₁ : ν.real A ≤ ν.real B + ν.real (A ∆ B) :=
    (measureReal_mono (show A ⊆ B ∪ (A ∆ B) by rw [Set.symmDiff_def]; tauto_set)).trans
      (measureReal_union_le _ _)
  have h₂ : ν.real Aᶜ ≤ ν.real Bᶜ + ν.real (A ∆ B) :=
    (measureReal_mono (show Aᶜ ⊆ Bᶜ ∪ (A ∆ B) by rw [Set.symmDiff_def]; tauto_set)).trans
      (measureReal_union_le _ _)
  have h₃ : ν.real Aᶜ ≤ 1 := by simpa using
    (measureReal_mono (μ := ν) (subset_univ (Aᶜ)))
  have h₄ : ν.real B ≤ 1 := by simpa using
    (measureReal_mono (μ := ν) (subset_univ B))
  have he₁ := mul_le_mul_of_nonneg_right h₁ (measureReal_nonneg (μ := ν) (s := Aᶜ))
  have he₂ := mul_le_mul_of_nonneg_left h₂ (measureReal_nonneg (μ := ν) (s := B))
  have he₃ := mul_le_mul_of_nonneg_left h₃ (measureReal_nonneg (μ := ν) (s := A ∆ B))
  have he₄ := mul_le_mul_of_nonneg_right h₄ (measureReal_nonneg (μ := ν) (s := A ∆ B))
  linarith [h B hB]

/-- Product ergodicity from exact independence of sufficiently distant
translates on a countable measure-dense family. -/
theorem ergodic_prod_of_independence (ht : Ergodic T μ) (hs : MeasurePreserving S ν ν)
    {C : Set (Set Y)} (hc : ν.MeasureDense C) (hcount : C.Countable)
    (hind : ∀ B ∈ C, ∃ N : ℕ, ∀ n > N, ν (B ∩ S^[n] ⁻¹' Bᶜ) = ν B * ν Bᶜ) :
    Ergodic (Prod.map T S) (μ.prod ν) := by
  refine Ergodic.of_preimage_eq (ht.toMeasurePreserving.prod hs) ?_
  intro A ha hi
  have he : ∀ᵐ x ∂μ, ∀ B ∈ C, ν.real B * ν.real Bᶜ ≤ 2 * ν.real ((Prod.mk x ⁻¹' A) ∆ B) :=
    (ae_ball_iff hcount).mpr (fun B hB =>
      estimate_ae ht.toMeasurePreserving hs ha hi (hc.measurable B hB) (hind B hB))
  let Z := {x : X | ν (Prod.mk x ⁻¹' A) = 0}
  have hz : MeasurableSet Z := (measurable_measure_prodMk_left (ν := ν) ha)
    (measurableSet_singleton 0)
  have htZ : T ⁻¹' Z = Z := by
    ext x
    change ν (Prod.mk (T x) ⁻¹' A) = 0 ↔ ν (Prod.mk x ⁻¹' A) = 0
    rw [← hs.measure_preimage (measurable_prodMk_left ha).nullMeasurableSet]
    change ν (Prod.mk x ⁻¹' (Prod.map T S ⁻¹' A)) = 0 ↔ _
    rw [hi]
  rw [eventuallyEmptyOrUniv_iff']
  rcases ht.toPreErgodic.measure_self_or_compl_eq_zero hz.nullMeasurableSet (by rw [htZ]) with h | h
  · right
    suffices μ.prod ν Aᶜ = 0 by simpa using this
    apply Measure.measure_prod_null_of_ae_null ha.compl
    have hu : ∀ᵐ x ∂μ, x ∉ Z := by simpa only [ae_iff, not_not, setOf_mem_eq] using h
    filter_upwards [he,hu] with x hx hx'
    exact (null_or_conull_of_approx hc (measurable_prodMk_left ha) hx).resolve_left hx'
  · left
    exact ae_eq_empty.mpr (Measure.measure_prod_null_of_ae_null ha (ae_iff.mpr h))

end BinaryShift
