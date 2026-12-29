module

public import BinaryShift.Conclusion
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

@[expose] public section


/-!
Bridges from the symbolic and dynamical formulations of Section 2.
The angle relations are stated on ℝ/ℤ. Thus a vanishing integer linear
combination of angles means that the same combination of arbitrary real
lifts is an integer. This includes the coefficient of 1 in the paper.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set Filter

/-- The nonnegative-time sequence, with the time-zero bit first. -/
def futureDigits (e : Bits) (n : ℕ) : Bool := e n

theorem measurable_futureDigits : Measurable futureDigits :=
  Measurable.of_eval fun n => measurable_pi_apply (n : ℤ)

/-- The cylinder-fibre formulation of nonatomicity is exactly nonatomicity
of the distribution of the whole one-sided process. -/
theorem atomlessFuture_iff (η : Measure Bits) :
    AtomlessFuture η ↔ NullSingletonClass (η.map futureDigits) := by
  have he (w : ℕ → Bool) : η.map futureDigits {w} = η {e | ∀ n : ℕ, e (n : ℤ) = w n} := by
    rw [Measure.map_apply measurable_futureDigits (measurableSet_singleton _)]
    congr 1
    ext e
    exact funext_iff
  exact ⟨fun h => ⟨fun w => (he w).trans (h w)⟩,
    fun h w => (he w).symm.trans (h.measure_singleton w)⟩

variable {r : ℕ}

/-- The countable union of all translates is an exactly invariant
representative of a set invariant modulo null sets. -/
theorem jointlyErgodic_iff_ae (μ : Measure (K r)) :
    JointlyErgodic μ ↔ (∀ a, MeasurePreserving (translate a) μ μ) ∧
      ∀ S : Set (K r), MeasurableSet S →
        (∀ a, (translate a) ⁻¹' S =ᵐ[μ] S) → μ S = 0 ∨ μ Sᶜ = 0 := by
  letI : Countable (Parameters r) := inferInstanceAs (Countable (Fin (r+2) → ℤ))
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun S hS hs =>
    h.2 S hS (fun a => by rw [hs a])⟩⟩
  intro S hS hs
  let U := ⋃ a : Parameters r, translate a ⁻¹' S
  have hu : MeasurableSet U := MeasurableSet.iUnion fun a => (h.1 a).measurable hS
  have hi (b : Parameters r) : translate b ⁻¹' U = U := by
    ext x
    simp only [U, mem_preimage, mem_iUnion, ← translate_mul]
    exact ⟨fun ⟨a,hx⟩ => ⟨a*b,hx⟩, fun ⟨a,hx⟩ => ⟨a*b⁻¹, by simpa using hx⟩⟩
  have hae : U =ᵐ[μ] S := by
    have hall : ∀ᵐ x ∂μ, ∀ a : Parameters r, x ∈ translate a ⁻¹' S ↔ x ∈ S :=
      ae_all_iff.mpr fun a => hs a
    filter_upwards [hall] with x hx
    change x ∈ U ↔ x ∈ S
    exact ⟨fun h => (hx _).mp (mem_iUnion.mp h).choose_spec,
      fun h => mem_iUnion.mpr ⟨1, (hx _).mpr h⟩⟩
  rw [← measure_congr hae, ← measure_congr hae.compl]
  exact h.2 U hu hi

/-- The selected auxiliary angles and 1 are rationally independent.
Multiplying a putative relation by the product of the nonzero edge gaps
turns it into a continuous character vanishing on a dense orbit. -/
theorem circleAngles_independent (r : ℕ) (c : Fin (r+2) → ℤ)
    (hc : ∑ i, c i • circleAngles r i = 0) : c = 0 := by
  let d := restGaps (auxWeight r)
  let b (i : Fin (r+2)) := ∏ j ∈ Finset.univ.erase i, d j
  let L (p : rotations × (Fin (r+2) → Phase)) := ∑ i, (b i * c i) • p.2 i
  have hL : Continuous L := continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_snd).zsmul _)
  have hz (p) : L p = 0 := by
    refine (circleAngles_dense r).induction_on (p := fun z => L z = 0) p
      (isClosed_eq hL continuous_const) (fun k => ?_)
    change (∑ i, (b i * c i) • (k • (d i • circleAngles r i))) = 0
    calc
      _ = (k * ∏ j, d j) • ∑ i, c i • circleAngles r i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← mul_smul]
        have hb : b i * d i = ∏ j, d j :=
          Finset.prod_erase_mul _ d (Finset.mem_univ _)
        rw [← hb]
        ring_nf
      _ = 0 := by rw [hc, smul_zero]
  funext i
  have hi := hz (1, Pi.single i (circleAngles r i))
  dsimp only [L] at hi
  rw [Finset.sum_eq_single i] at hi
  · rw [Pi.single_eq_same, ← addOrderOf_dvd_iff_zsmul_eq_zero] at hi
    have hθ : addOrderOf (circleAngles r i) = 0 :=
      AddCircle.denseRange_zsmul_iff.mp
        (denseRange_zsmul_iff_nsmul.mpr (circleAngles_forward r i))
    rw [hθ, Int.natCast_zero, zero_dvd_iff] at hi
    have hb : b i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => aux_gap j)
    exact (mul_eq_zero.mp hi).resolve_left hb
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, smul_zero]
  · simp

/-- Choose the extra first rotation from the minimal example. For a fixed
nonzero first coefficient and a fixed tuple of remaining coefficients,
each forbidden angle has a real lift of the form (k − x) / m. The union
of the forbidden angles is countable and therefore Haar-null. -/
theorem exists_independent_first (r : ℕ) :
    ∃ θ : Phase, DenseRange (fun n : ℕ => n • θ) ∧
      ∀ (m : ℤ) (c : Fin (r+2) → ℤ),
        m • θ + ∑ i, c i • circleAngles r i = 0 → m = 0 ∧ c = 0 := by
  choose x _ hx using fun c : Fin (r+2) → ℤ =>
    AddCircle.eq_coe_Ico (∑ i, c i • circleAngles r i)
  let bad (t : ℤ × ℤ × (Fin (r+2) → ℤ)) : Phase :=
    (((t.1 : ℝ) - x t.2.2) / (t.2.1 : ℝ) : ℝ)
  have hnull : ∀ᵐ θ ∂(volume : Measure Phase), θ ∉ range bad := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using (countable_range bad).measure_zero volume
  obtain ⟨θ,hθ⟩ := hnull.exists
  have hind (m : ℤ) (c : Fin (r+2) → ℤ)
      (he : m • θ + ∑ i, c i • circleAngles r i = 0) : m = 0 ∧ c = 0 := by
    by_cases hm : m = 0
    · subst m
      simp only [zero_smul, zero_add] at he
      exact ⟨rfl, circleAngles_independent r c he⟩
    obtain ⟨t,_,ht⟩ := AddCircle.eq_coe_Ico θ
    rw [← ht, ← hx c, ← AddCircle.coe_zsmul, ← AddCircle.coe_add,
      AddCircle.coe_eq_zero_iff] at he
    obtain ⟨k,hk⟩ := he
    simp only [zsmul_eq_mul, mul_one] at hk
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    exfalso
    refine hθ ⟨(k,m,c), ?_⟩
    change ((((k : ℝ) - x c) / (m : ℝ) : ℝ) : Phase) = θ
    rw [hk, add_sub_cancel_right, mul_div_cancel_left₀ _ hm', ht]
  refine ⟨θ, denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_iff.mpr ?_), hind⟩
  have h := (hind (addOrderOf θ : ℤ) 0 (by simp [addOrderOf_nsmul_eq_zero])).1
  exact_mod_cast h

end BinaryShift
