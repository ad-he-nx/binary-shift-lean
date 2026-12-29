module

public import BinaryShift.EntropyDefs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Shannon entropy of finite observations

The marginal and joint laws are finite sums of fiber probabilities. Subadditivity
uses the elementary scalar inequality log u ≤ u − 1 and includes zero-probability
fibers. The comparison theorem only needs the partition refinement relation.
-/

noncomputable section
namespace BinaryShift.Entropy
open MeasureTheory Set Real

variable {X Y α β : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]

theorem H_comp {ν : Measure Y} {g : Y → α} {f : X → Y}
    (hg : Measurable g) (hf : MeasurePreserving f μ ν) : H μ (g ∘ f) = H ν g := by
  apply Finset.sum_congr rfl
  intro a _
  rw [Set.preimage_comp, hf.measureReal_preimage (hg (measurableSet_singleton a)).nullMeasurableSet]

variable [IsProbabilityMeasure μ] {f : X → α} {g : X → β}

theorem sum_fibers (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f) :
    (∑ a, μ.real (f ⁻¹' {a})) = 1 := by
  rw [sum_measureReal_preimage_singleton _ (fun a _ => hf (measurableSet_singleton a))]
  simp

private theorem sum_inter_fibers (μ : Measure X) [IsProbabilityMeasure μ] (hg : Measurable g)
    {A : Set X} (ha : MeasurableSet A) :
    (∑ b, μ.real (A ∩ g ⁻¹' {b})) = μ.real A := by
  have he : A = ⋃ b, A ∩ g ⁻¹' {b} := by ext x; simp
  have hdis : Pairwise (fun i j => Disjoint (A ∩ g ⁻¹' {i}) (A ∩ g ⁻¹' {j})) := by
    intro i j hij
    exact disjoint_left.mpr fun x hx hy =>
      hij ((show g x = i from hx.2).symm.trans hy.2)
  exact (measureReal_iUnion_fintype (μ := μ)
    (f := fun b => A ∩ g ⁻¹' {b}) hdis
    (fun b => ha.inter (hg (measurableSet_singleton b)))).symm.trans
    (congrArg μ.real he.symm)

private theorem entropy_by_rows (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hg : Measurable g) :
    H μ f = ∑ a, ∑ b, -μ.real (f ⁻¹' {a} ∩ g ⁻¹' {b}) * log (μ.real (f ⁻¹' {a})) := by
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul, Finset.sum_neg_distrib,
    sum_inter_fibers μ hg (hf (measurableSet_singleton a))]
  rfl

private theorem entropy_by_cols (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hg : Measurable g) :
    H μ g = ∑ a, ∑ b, -μ.real (f ⁻¹' {a} ∩ g ⁻¹' {b}) * log (μ.real (g ⁻¹' {b})) := by
  rw [entropy_by_rows μ hg hf, Finset.sum_comm]
  simp_rw [inter_comm (g ⁻¹' _) (f ⁻¹' _)]

/-- Deterministic processing cannot increase Shannon entropy. -/
theorem H_mono (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x y, g x = g y → f x = f y) : H μ f ≤ H μ g := by
  rw [entropy_by_rows μ hf hg, entropy_by_cols μ hf hg]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases he : (f ⁻¹' {a} ∩ g ⁻¹' {b}).Nonempty
  · obtain ⟨x,hx,hx'⟩ := he
    have hs : g ⁻¹' {b} ⊆ f ⁻¹' {a} := by
      intro y hy
      exact (h y x ((show g y = b from hy).trans (Eq.symm hx'))).trans hx
    by_cases hz : μ.real (g ⁻¹' {b}) = 0
    · have hzero := measureReal_mono_null (inter_subset_right (s := f ⁻¹' {a})) hz
      simp [hzero]
    exact mul_le_mul_of_nonpos_left
      (Real.log_le_log (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)) (measureReal_mono hs))
      (neg_nonpos.mpr measureReal_nonneg)
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp

/-- Pointwise form of the relative entropy bound, allowing p = 0. -/
private theorem entropy_point {p a b : ℝ} (hp : 0 ≤ p) (ha : p ≤ a) (hb : p ≤ b) :
    Real.negMulLog p ≤ -p * log a + -p * log b + (a*b - p) := by
  rcases hp.eq_or_lt with he | hp
  · rw [← he]
    simpa using mul_nonneg (he.symm ▸ ha : 0 ≤ a) (he.symm ▸ hb : 0 ≤ b)
  have ha' := hp.trans_le ha
  have hb' := hp.trans_le hb
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha' hb') hp)
  rw [Real.log_div (mul_pos ha' hb').ne' hp.ne', Real.log_mul ha'.ne' hb'.ne',
    ] at h
  have he := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at he
  unfold Real.negMulLog
  linarith

theorem H_pair (hf : Measurable f) (hg : Measurable g) :
    H μ (fun x => (f x,g x)) ≤ H μ f + H μ g := by
  let p := fun a b => μ.real (f ⁻¹' {a} ∩ g ⁻¹' {b})
  let r := fun a => μ.real (f ⁻¹' {a})
  let c := fun b => μ.real (g ⁻¹' {b})
  have sum_c : ∑ b, c b = 1 := sum_fibers μ hg
  have sum_p (a) : ∑ b, p a b = r a :=
    sum_inter_fibers μ hg (hf (measurableSet_singleton a))
  have hz : (∑ a, ∑ b, (r a * c b - p a b)) = 0 := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_c, sum_p, mul_one, sub_self]
  have he : H μ (fun x => (f x,g x)) = ∑ a, ∑ b, Real.negMulLog (p a b) := by
    rw [H, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have heq : (fun x => (f x,g x)) ⁻¹' {(a,b)} = f ⁻¹' {a} ∩ g ⁻¹' {b} := by
      ext x
      simp
    rw [heq]
  rw [he, entropy_by_rows μ hf hg, entropy_by_cols μ hf hg]
  calc
    _ ≤ ∑ a, ∑ b, (-p a b * log (r a) + -p a b * log (c b) + (r a * c b - p a b)) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      exact entropy_point measureReal_nonneg (measureReal_mono inter_subset_left)
        (measureReal_mono inter_subset_right)
    _ = _ := by
      simp only [Finset.sum_add_distrib, hz, add_zero]
      rfl

theorem H_tuple {n : ℕ} {f : X → Fin n → α} (hf : Measurable f) :
    H μ f ≤ ∑ i, H μ (fun x => f x i) := by
  induction n with
  | zero =>
    have h := H_mono (μ := μ) hf (measurable_const (a := ()))
      (fun _ _ _ => Subsingleton.elim _ _)
    simpa [H] using h
  | succ n ih =>
    let F (x : X) := f x 0
    let G (x : X) (i : Fin n) := f x i.succ
    have hF : Measurable F := (measurable_pi_apply _).comp hf
    have hG : Measurable G := Measurable.of_eval fun _ => (measurable_pi_apply _).comp hf
    have h : ∀ x y, (F x,G x) = (F y,G y) → f x = f y := by
      intro x y he
      obtain ⟨hl,hr⟩ := Prod.mk.inj he
      exact funext fun i => Fin.cases hl (fun j => congrFun hr j) i
    rw [Fin.sum_univ_succ]
    exact (H_mono hf (hF.prodMk hG) h).trans ((H_pair hF hG).trans
      (add_le_add le_rfl (ih hG)))

end BinaryShift.Entropy
