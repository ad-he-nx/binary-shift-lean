module

public import BinaryShift.Padic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section


/-!
The additive plane argument of §2.3. We use only one nonzero finite coordinate,
and a single inverse dilation on the finite axis. The first step needs neither.
-/
noncomputable section
namespace BinaryShift

open Filter Topology

variable (H : AddSubgroup (ℝ × ℚ_[3]))

/-- The real projection of the part of H in the integral strip. -/
def stripProjection : AddSubgroup ℝ where
  carrier := {x : ℝ | ∃ y : ℚ_[3], ‖y‖ ≤ 1 ∧ (x,y) ∈ H}
  zero_mem' := ⟨0, by simp, H.zero_mem⟩
  add_mem' := by
    rintro x x' ⟨y,hy,h⟩ ⟨y',hy',h'⟩
    exact ⟨y + y', (Padic.nonarchimedean _ _).trans (max_le hy hy'), H.add_mem h h'⟩
  neg_mem' := by
    rintro x ⟨y,hy,h⟩
    exact ⟨-y, by simpa using hy, H.neg_mem h⟩

private theorem coe_continuous : Continuous fun y : ℤ_[3] => (y : ℚ_[3]) :=
  continuous_subtypeVal

theorem stripProjection_closed (hc : IsClosed (H : Set (ℝ × ℚ_[3]))) :
    IsClosed (stripProjection H : Set ℝ) := by
  let f : ℝ × ℤ_[3] → ℝ × ℚ_[3] := fun p => (p.1, p.2)
  have hf : Continuous f := continuous_fst.prodMk (coe_continuous.comp continuous_snd)
  have he : (stripProjection H : Set ℝ) = Prod.fst '' (f ⁻¹' (H : Set (ℝ × ℚ_[3]))) := by
    ext x
    constructor
    · rintro ⟨y, hy, hx⟩
      exact ⟨(x, ⟨y, hy⟩), hx, rfl⟩
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact ⟨y, y.2, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hc.preimage hf)

theorem stripProjection_surjective (hc : IsClosed (H : Set (ℝ × ℚ_[3])))
    (hr : ¬ Set.Countable {x : ℝ | ∃ y : ℚ_[3], ‖y‖ ≤ 1 ∧ (x,y) ∈ H}) (x : ℝ) :
    ∃ y : ℚ_[3], ‖y‖ ≤ 1 ∧ (x, y) ∈ H := by
  change x ∈ stripProjection H
  rcases (stripProjection H).dense_or_isCyclic with hd | ⟨a, ha⟩
  · have hx := hd x
    rw [(stripProjection_closed H hc).closure_eq] at hx
    exact hx
  · exfalso
    apply hr
    change Set.Countable (stripProjection H : Set ℝ)
    have : Countable (stripProjection H) := Function.Surjective.countable ha
    exact Set.countable_coe_iff.mp this

/-- Lift smaller and smaller real coordinates inside the strip, then use
integer multiples to contract their finite coordinates while fixing the real one. -/
theorem force_real_axis (hc : IsClosed (H : Set (ℝ × ℚ_[3])))
    (hr : ¬ Set.Countable {x : ℝ | ∃ y : ℚ_[3], ‖y‖ ≤ 1 ∧ (x,y) ∈ H}) (x : ℝ) :
    (x, (0 : ℚ_[3])) ∈ H := by
  choose y hy hm using fun n : ℕ => stripProjection_surjective H hc hr (x / 3 ^ n)
  have ht : Tendsto (fun n : ℕ => (3 : ℚ_[3]) ^ n * y n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_three_lt_one)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (hy n)
  refine hc.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds ht) (Eventually.of_forall ?_)
  intro n
  have hn := H.nsmul_mem (hm n) (3 ^ n)
  change ((3 ^ n : ℕ) • (x / 3 ^ n), (3 ^ n : ℕ) • y n) ∈ H at hn
  simpa [nsmul_eq_mul, mul_div_cancel₀ _ (show (3 : ℝ) ^ n ≠ 0 by positivity)] using hn

/-- An entire integral ball follows from one nonzero finite parameter. -/
theorem force_finite_ball (hc : IsClosed (H : Set (ℝ × ℚ_[3])))
    {t : ℚ_[3]} (ht : ((0 : ℝ),t) ∈ H) (u : ℤ_[3]) :
    ((0 : ℝ), (u : ℚ_[3]) * t) ∈ H := by
  refine DenseRange.induction_on (PadicInt.denseRange_natCast (p := 3)) u ?_ ?_
  · exact hc.preimage (continuous_const.prodMk (coe_continuous.mul continuous_const))
  · intro n
    have hu := H.nsmul_mem ht n
    change (n • (0 : ℝ), n • t) ∈ H at hu
    simpa [nsmul_eq_mul] using hu

/-- Expand the ball by a single inverse dilation and its iterates. -/
theorem force_finite_axis (hc : IsClosed (H : Set (ℝ × ℚ_[3])))
    {t : ℚ_[3]} (ht : ((0 : ℝ),t) ∈ H) (ht0 : t ≠ 0)
    {q : ℚ_[3]} (hq : ‖q‖ < 1)
    (hd : ∀ y : ℚ_[3], ((0 : ℝ),q*y) ∈ H → ((0 : ℝ),y) ∈ H) (y : ℚ_[3]) :
    ((0 : ℝ), y) ∈ H := by
  have hlim : Tendsto (fun n : ℕ => q ^ n * y / t) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const y).div_const t
  obtain ⟨n, hn⟩ := (hlim.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℚ_[3])‖ < 1))).exists
  have hm := force_finite_ball H hc ht ⟨q ^ n * y / t, le_of_lt hn⟩
  change ((0 : ℝ), q ^ n * y / t * t) ∈ H at hm
  rw [div_mul_cancel₀ _ ht0] at hm
  clear hn
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    apply ih
    apply hd
    rwa [pow_succ', mul_assoc] at hm

/-- Plane forcing, in a form applicable to the preimage of a supporting
subgroup on any of the additive edge planes. -/
theorem force_plane (hc : IsClosed (H : Set (ℝ × ℚ_[3])))
    (hr : ¬ Set.Countable {x : ℝ | ∃ y : ℚ_[3], ‖y‖ ≤ 1 ∧ (x,y) ∈ H})
    (hp : ∃ (x : ℝ) (y : ℚ_[3]), (x,y) ∈ H ∧ y ≠ 0)
    {q : ℚ_[3]} (hq : ‖q‖ < 1)
    (hd : ∀ y : ℚ_[3], ((0 : ℝ),q*y) ∈ H → ((0 : ℝ),y) ∈ H) :
    H = ⊤ := by
  obtain ⟨x,t,hxt,ht0⟩ := hp
  have ht : ((0 : ℝ),t) ∈ H := by
    simpa using H.sub_mem hxt (force_real_axis H hc hr x)
  apply top_unique
  rintro ⟨u,v⟩ _
  simpa using H.add_mem (force_real_axis H hc hr u) (force_finite_axis H hc ht ht0 hq hd v)

end BinaryShift
