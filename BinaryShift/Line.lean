module

public import BinaryShift.Homogeneous
public import BinaryShift.Power

@[expose] public section


/-!
# Real lines in supporting subgroups

Choose a convergent subsequence of unit directions of small real unipotents.
Appropriate powers approximate a prescribed multiple of the limiting direction
while the finite components still tend to the identity. The resulting line
is enough to exclude positive mass on the compact carrier.
-/

open Filter MeasureTheory Set Topology

noncomputable section
namespace BinaryShift
open Cycle

variable {s : ℕ} [NeZero s]

/-- Discrete multiples of a positive step size tending to zero approximate
any fixed nonnegative real number from below. -/
private theorem round_down {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (h : Tendsto d atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (⌊t / d n⌋₊ : ℝ) * d n) atTop (𝓝 t) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  have h₁ := (le_div_iff₀ (hd n)).mp (Nat.floor_le (div_nonneg ht (hd n).le))
  have h₂ := (div_lt_iff₀ (hd n)).mp (Nat.lt_floor_add_one (t / d n))
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith

omit [NeZero s] in
private theorem choose_direction {x : ℕ → Fin s → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (hne : ∀ n, x n ≠ 0) : ∃ v : Fin s → ℝ, v ≠ 0 ∧
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ t : ℝ, 0 ≤ t →
      ∃ m : ℕ → ℕ, Tendsto (fun n => m n • x (k n)) atTop (𝓝 (t • v)) := by
  let y (n : ℕ) := ‖x n‖⁻¹ • x n
  have hs (n : ℕ) : y n ∈ Metric.sphere (0 : Fin s → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, show y n = _ from rfl, norm_smul, norm_inv,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne n))]
  obtain ⟨v, hv, k, hk, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hs
  refine ⟨v, ?_, k, hk, ?_⟩
  · intro h
    simp [h] at hv
  intro t ht
  let m := fun n => ⌊t / ‖x (k n)‖⌋₊
  refine ⟨m, ?_⟩
  have hd : Tendsto (fun n => ‖x (k n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using (hx.comp hk.tendsto_atTop).norm
  have hr : Tendsto (fun n => (m n : ℝ) * ‖x (k n)‖) atTop (𝓝 t) :=
    round_down (fun n => norm_pos_iff.mpr (hne (k n))) hd ht
  have he (n) : ((m n : ℝ) * ‖x (k n)‖) • (y ∘ k) n = m n • x (k n) := by
    change ((m n : ℝ) * ‖x (k n)‖) • (‖x (k n)‖⁻¹ • x (k n)) = _
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne (k n))),
      mul_one, Nat.cast_smul_eq_nsmul]
  simpa only [he] using hr.smul hlim

/-- An entire line of pure real unipotents, trivial at the finite place. -/
def realLine (v : Fin s → ℝ) (t : ℝ) : Ambient (Idx s) :=
  unipotent (fun i => (t * v i, 0))

theorem realMap_realLine (v : Fin s → ℝ) (t : ℝ) :
    realMap (realLine v t) = unipotent (t • v) :=
  real_unipotent _

theorem finiteMap_realLine (v : Fin s → ℝ) (t : ℝ) :
    finiteMap (realLine v t) = 1 := by
  rw [realLine, finite_unipotent]
  exact unipotent_zero

@[fun_prop] theorem continuous_realLine (v : Fin s → ℝ) : Continuous (realLine v) :=
  continuous_unipotent.comp (continuous_pi fun i =>
    (continuous_id.mul (continuous_const (y := v i))).prodMk continuous_const)

theorem realLine_neg (v : Fin s → ℝ) (t : ℝ) :
    realLine v (-t) = (realLine v t)⁻¹ := by
  apply two_place_ext
  · rw [realMap_realLine, map_inv, realMap_realLine, unipotent_inv, neg_smul]
  · rw [finiteMap_realLine, map_inv, finiteMap_realLine, inv_one]

private theorem unipotent_pow (x : Fin s → ℝ) (n : ℕ) :
    unipotent x ^ n = unipotent (n • x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, succ_nsmul, unipotent_add]

omit [NeZero s] in
private theorem tendsto_ambient {a : ℕ → Ambient (Idx s)} {b : Ambient (Idx s)}
    (hr : Tendsto (fun n => realMap (a n)) atTop (𝓝 (realMap b)))
    (hf : Tendsto (fun n => finiteMap (a n)) atTop (𝓝 (finiteMap b))) :
    Tendsto a atTop (𝓝 b) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have er := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_subtype_rng.mp hr) i) j
  have ef := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_subtype_rng.mp hf) i) j
  exact er.prodMk_nhds ef

private theorem tendsto_parameters {a : ℕ → Ambient (Idx s)} (ha : Tendsto a atTop (𝓝 1))
    {x : ℕ → Fin s → ℝ} (hx : ∀ n, realMap (a n) = unipotent (x n)) :
    Tendsto x atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h := (continuous_entry (i, true) (i+1, false)).fst.continuousAt.tendsto.comp ha
  have e (g : Ambient (Idx s)) : (g (i,true) (i+1,false)).1 =
      realMap g (i,true) (i+1,false) := rfl
  simpa only [Function.comp_def, e, hx, map_one, unipotent_val, U_entry,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Prod.mk.injEq, Bool.true_eq_false,
    and_false, ite_false, Prod.fst_zero, Pi.zero_apply] using h

/-- The subgroup contains a nonzero pure real line. -/
theorem real_line_of_small_unipotents (L : Subgroup (Ambient (Idx s)))
    (hl : IsClosed (L : Set (Ambient (Idx s))))
    (hs : ∃ a : ℕ → Ambient (Idx s), Tendsto a atTop (𝓝 1) ∧ ∀ n, a n ∈ L ∧
      realMap (a n) ≠ 1 ∧ ∃ x : Fin s → ℝ, realMap (a n) = unipotent x) :
    ∃ v : Fin s → ℝ, v ≠ 0 ∧ ∀ t : ℝ, realLine v t ∈ L := by
  obtain ⟨a, ha, hmem⟩ := hs
  choose x hx using fun n => (hmem n).2.2
  have hn (n) : x n ≠ 0 := by
    intro h
    exact (hmem n).2.1 (by rw [hx, h, unipotent_zero])
  obtain ⟨v, hv, k, hk, hdir⟩ := choose_direction (tendsto_parameters ha hx) hn
  have ht (t : ℝ) (ht : 0 ≤ t) : realLine v t ∈ L := by
    obtain ⟨m, hm⟩ := hdir t ht
    have hr : Tendsto (fun n => realMap (a (k n) ^ m n)) atTop
        (𝓝 (realMap (realLine v t))) := by
      simp only [map_pow, hx, unipotent_pow, realMap_realLine]
      exact (continuous_unipotent.tendsto _).comp hm
    have hf : Tendsto (fun n => finiteMap (a (k n) ^ m n)) atTop
        (𝓝 (finiteMap (realLine v t))) := by
      rw [finiteMap_realLine]
      exact finite_powers_tendsto (ha.comp hk.tendsto_atTop) m
    exact hl.mem_of_tendsto (tendsto_ambient hr hf)
      (Eventually.of_forall fun n => L.pow_mem (hmem _).1 _)
  refine ⟨v, hv, fun t => ?_⟩
  rcases le_total 0 t with hp | hm
  · exact ht t hp
  · simpa only [realLine_neg, inv_inv] using L.inv_mem (ht (-t) (neg_nonneg.mpr hm))

/-- The real parameter can be recovered, up to scale and translation, from
the first nonzero coordinate in the direction of the line. -/
theorem null_line_times (v : Fin s → ℝ) (hv : v ≠ 0) (x : Space (Idx s)) :
    volume {t : ℝ | realLine v t • x ∈ carrierSet s} = 0 := by
  haveI := countable_lattice (Idx s)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let c : lattice (Idx s) → ℝ :=
    fun d => realMap (g * d.val) (i, true) (i + 1, false)
  let A : lattice (Idx s) → Set ℝ :=
    fun d => (· * v i) ⁻¹' ((fun t => t + c d) ⁻¹' range future)
  have hA (d) : volume (A d) = 0 := by
    rw [show A d = _ from rfl, Real.volume_preimage_mul_right hi,
      measure_preimage_add_right, volume_range_future, mul_zero]
  refine measure_mono_null ?_ (measure_iUnion_null hA)
  rintro t ⟨p, hp⟩
  let a := realLine v t
  have he : (QuotientGroup.mk (a * g) : Space (Idx s)) = phi p := hp.symm
  let d : lattice (Idx s) := ⟨(a * g)⁻¹ * representative p, coset_eq.mp he⟩
  have hd : g * d.val = a⁻¹ * representative p := by
    change g * ((a * g)⁻¹ * representative p) = _
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  refine mem_iUnion.mpr ⟨d, ?_⟩
  have hc : c d = -(t * v i) + future (p.2 i) := by
    unfold c
    rw [hd, map_mul, map_inv, real_representative, realMap_realLine,
      unipotent_inv, ← unipotent_add]
    change U _ (i, true) (i + 1, false) = _
    simp
  change t * v i + c d ∈ range future
  rw [hc, add_neg_cancel_left]
  exact mem_range_self _

variable [MeasurableSpace (Space (Idx s))] [BorelSpace (Space (Idx s))]

/-- Every invariant finite measure assigns zero mass to the carrier if
the subgroup has small elements with nontrivial real unipotent parts. -/
theorem carrier_null_of_small_unipotents (ν : Measure (Space (Idx s))) [IsFiniteMeasure ν]
    (L : Subgroup (Ambient (Idx s))) (hl : IsClosed (L : Set (Ambient (Idx s))))
    (hi : ∀ a ∈ L, MeasurePreserving (fun x => a • x) ν ν)
    (hs : ∃ a : ℕ → Ambient (Idx s), Tendsto a atTop (𝓝 1) ∧ ∀ n, a n ∈ L ∧
      realMap (a n) ≠ 1 ∧ ∃ x : Fin s → ℝ, realMap (a n) = unipotent x) :
    ν (carrierSet s) = 0 := by
  obtain ⟨v, hv, hm⟩ := real_line_of_small_unipotents L hl hs
  let A := {p : ℝ × Space (Idx s) | realLine v p.1 • p.2 ∈ carrierSet s}
  have hA : MeasurableSet A :=
    compact_carrier.measurableSet.preimage
      (((continuous_realLine v).comp continuous_fst).smul continuous_snd).measurable
  have hz : (volume.prod ν) A = 0 := by
    rw [Measure.prod_apply_symm hA]
    have he : (fun x => volume ((fun t => (t,x)) ⁻¹' A)) = fun _ => 0 :=
      funext (null_line_times v hv)
    rw [he, lintegral_zero]
  obtain ⟨t, ht⟩ := (Measure.measure_ae_null_of_prod_null hz).exists
  rw [← (hi _ (hm t)).measure_preimage compact_carrier.measurableSet.nullMeasurableSet]
  exact ht

end BinaryShift
