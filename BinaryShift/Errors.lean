module

public import BinaryShift.EntropyDefs

@[expose] public section


/-! A finite correction alphabet for approximate observations. -/
noncomputable section
namespace BinaryShift.Entropy
open MeasureTheory Set Filter Topology
open scoped Classical

variable {X α : Type} [MeasurableSpace X] [MeasurableSpace α] [MeasurableSingletonClass α]
  {μ : Measure X} [IsProbabilityMeasure μ]

def correction (f g : X → α) (x : X) : α ⊕ Unit :=
  if f x = g x then Sum.inr () else Sum.inl (f x)

omit [MeasurableSpace X] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem corrected {f g : X → α} {x y : X} (hc : correction f g x = correction f g y)
    (hg : g x = g y) : f x = f y := by
  unfold correction at hc
  split_ifs at hc <;> simp_all

variable [Fintype α]

instance correctionSingletons : MeasurableSingletonClass (α ⊕ Unit) :=
  ⟨fun _ => measurableSet_sum_iff.mpr ⟨(Set.toFinite _).measurableSet,
    (Set.toFinite _).measurableSet⟩⟩

theorem measurable_correction {f g : X → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (correction f g) := by
  have he : MeasurableSet {x | f x = g x} :=
    (hf.prodMk hg) (Set.toFinite (diagonal α)).measurableSet
  exact Measurable.ite he measurable_const (measurable_inl.comp hf)

theorem small_entropy (c : α) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : X → α), Measurable f → μ.real {x | f x ≠ c} < δ →
      H μ f ≤ ε := by
  have : Nonempty α := ⟨c⟩
  let m := (Fintype.card α : ℝ)
  have hm : 0 < m := by unfold m; positivity
  have hc : ∀ a : α, ∃ d : ℝ, 0 < d ∧ ∀ p : ℝ,
      dist p (if a = c then (1:ℝ) else 0) < d → Real.negMulLog p < ε / m := by
    intro a
    let t := if a = c then (1 : ℝ) else 0
    have ht : Real.negMulLog t = 0 := by unfold t; split <;> simp
    have hlt : Real.negMulLog t < ε / m := by rw [ht]; exact div_pos he hm
    obtain ⟨d,hd,hh⟩ := Metric.mem_nhds_iff.mp
      ((Real.continuous_negMulLog.continuousAt (x := t)).preimage_mem_nhds (gt_mem_nhds hlt))
    exact ⟨d,hd,fun _ hp => hh hp⟩
  choose d hd hb using hc
  refine ⟨Finset.univ.inf' Finset.univ_nonempty d,
    (Finset.lt_inf'_iff _).mpr (fun i _ => hd i), ?_⟩
  intro f hf hp
  have h (a : α) : Real.negMulLog (μ.real (f ⁻¹' {a})) < ε / m := by
    apply hb a
    apply lt_of_lt_of_le _ (Finset.inf'_le _ (Finset.mem_univ a))
    refine lt_of_le_of_lt ?_ hp
    rw [Real.dist_eq]
    split
    · next eq =>
      subst a
      rw [← probReal_univ (μ := μ),
        abs_of_nonpos (sub_nonpos.mpr (measureReal_mono (subset_univ _))), neg_sub]
      exact (measureReal_compl (hf (measurableSet_singleton c))).symm.le
    · next ha =>
      rw [sub_zero, abs_of_nonneg measureReal_nonneg]
      refine measureReal_mono ?_
      intro x hx h'
      exact ha ((show f x = a from hx).symm.trans h')
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun a _ => (h a).le))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact (mul_div_cancel₀ ε hm.ne').le

theorem correction_entropy (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f g : X → α), Measurable f → Measurable g →
      μ.real {x | f x ≠ g x} < δ → H μ (correction f g) ≤ ε := by
  obtain ⟨δ,hd,h⟩ := small_entropy (μ := μ) (Sum.inr () : α ⊕ Unit) ε he
  refine ⟨δ,hd,fun f g hf hg hfg => h _ (measurable_correction hf hg) ?_⟩
  refine lt_of_le_of_lt (measureReal_mono ?_) hfg
  intro x hx heq
  exact hx (ite_eq_left heq)

end BinaryShift.Entropy
