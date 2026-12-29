module

public import BinaryShift.KS
public import Mathlib.Analysis.Subadditive

@[expose] public section


/-!
# The entropy convention in Theorem 2(i)

A finite measurable partition is specified by its finite-valued labelling
function. A length-n name labels the join of the first n inverse images of
that partition. For an invariant probability the normalized entropies of
these joins converge. Here we identify the project's upper-bound definition
with the supremum of the actual limits over all finite partitions.
-/
noncomputable section
namespace BinaryShift.Entropy
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X α : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X}
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {f : X → α}

def normalized (μ : Measure X) (T : X → X) (f : X → α) (n : ℕ) : ℝ :=
  H μ (names T f n) / n

/-- Supremum of the Shannon entropy rates of all finite partitions.
The theorem `normalized_tendsto` justifies the use of an ordinary limit. -/
def partitionEntropy (μ : Measure X) (T : X → X) : ℝ≥0∞ :=
  ⨆ (β : Type) (_ : Fintype β) (_ : MeasurableSpace β) (_ : MeasurableSingletonClass β)
    (g : X → β) (_ : Measurable g), ENNReal.ofReal (limUnder atTop (normalized μ T g))

variable [IsProbabilityMeasure μ]

theorem names_subadditive (ht : MeasurePreserving T μ μ) (hf : Measurable f) :
    Subadditive fun n => H μ (names T f n) := by
  intro m n
  let g := names T f n ∘ T^[m]
  have h₁ := measurable_names ht.measurable hf m
  have h₂ : Measurable g := (measurable_names ht.measurable hf n).comp (ht.iterate m).measurable
  have h : ∀ x y, (names T f m x, g x) = (names T f m y, g y) →
      names T f (m+n) x = names T f (m+n) y := by
    intro x y he
    obtain ⟨hl,hr⟩ := Prod.mk.inj he
    funext i
    by_cases hi : i.val < m
    · exact congrFun hl ⟨i.val,hi⟩
    · have h' := congrFun hr ⟨i.val - m, by omega⟩
      simpa only [g, Function.comp_apply, names, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (le_of_not_gt hi)] using h'
  have hg : H μ g = H μ (names T f n) :=
    H_comp (measurable_names ht.measurable hf n) (ht.iterate m)
  exact (H_mono (measurable_names ht.measurable hf _) (h₁.prodMk h₂) h).trans
    ((H_pair h₁ h₂).trans_eq (congrArg (H μ (names T f m) + ·) hg))

theorem normalized_tendsto (ht : MeasurePreserving T μ μ) (hf : Measurable f) :
    Tendsto (normalized μ T f) atTop (𝓝 (limUnder atTop (normalized μ T f))) := by
  have hb : BddBelow (range (normalized μ T f)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one) (Nat.cast_nonneg _)
  have hl : Tendsto (normalized μ T f) atTop (𝓝 (names_subadditive ht hf).lim) :=
    (names_subadditive ht hf).tendsto_lim hb
  rwa [hl.limUnder_eq]

theorem partitionEntropy_le_iff (ht : MeasurePreserving T μ μ) {h : ℝ} (hh : 0 ≤ h) :
    partitionEntropy μ T ≤ ENNReal.ofReal h ↔ Bound μ T h := by
  unfold partitionEntropy
  simp only [iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hh]
  constructor
  · intro hlim β hnβ hmeas hsingle g hg ε hε
    have hu := (normalized_tendsto ht hg).eventually
      (gt_mem_nhds ((hlim β hnβ hmeas hsingle g hg).trans_lt (lt_add_of_pos_right h hε)))
    filter_upwards [hu, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    have hp : (0 : ℝ) < n := by exact_mod_cast hn'
    rw [mul_comm]
    exact ((div_lt_iff₀ hp).mp hn).le
  · intro hb β _ _ _ g hg
    apply le_of_forall_pos_le_add
    intro ε hε
    refine le_of_tendsto (normalized_tendsto ht hg) ?_
    filter_upwards [hb β g hg ε hε, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    exact (div_le_iff₀ (by exact_mod_cast hn' : (0 : ℝ) < n)).mpr (by rwa [mul_comm])

/-- Equality with the supremum-of-limits definition, including infinity. -/
theorem ks_eq_partitionEntropy (ht : MeasurePreserving T μ μ) :
    ks μ T = partitionEntropy μ T := by
  apply le_antisymm
  · by_cases hi : partitionEntropy μ T = ∞
    · simp [hi]
    have hb := (partitionEntropy_le_iff ht
      (ENNReal.toReal_nonneg (a := partitionEntropy μ T))).mp
      (le_of_eq (ENNReal.ofReal_toReal hi).symm)
    exact (ks_le ENNReal.toReal_nonneg hb).trans_eq (ENNReal.ofReal_toReal hi)
  · exact le_iInf fun b => (partitionEntropy_le_iff ht b.property.1).mpr b.property.2

end BinaryShift.Entropy
