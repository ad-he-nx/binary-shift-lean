module

public import BinaryShift.Action
public import BinaryShift.Forcing

@[expose] public section


/-!
The actual additive planes in the special linear group (§2.3).

For each cyclic edge we need only one untwisted dilation with positive gap.
All the edge planes are forced simultaneously for a positive set of twists.
-/

open MeasureTheory Set

noncomputable section
namespace BinaryShift
open Cycle

variable {s : ℕ} [NeZero s]

/-- The two-place edge plane conjugated by the finite twist. -/
def edge (u : rotations) (i : Fin s) (z : Places) : Ambient (Idx s) :=
  twist (unitAtThree u) * unipotent (Pi.single i z) * (twist (unitAtThree u))⁻¹

@[simp] theorem edge_zero (u : rotations) (i : Fin s) : edge u i 0 = 1 := by
  simp [edge, -twist_inv]

theorem edge_add (u : rotations) (i : Fin s) (z z' : Places) :
    edge u i (z + z') = edge u i z * edge u i z' := by
  unfold edge
  rw [Pi.single_add, unipotent_add]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem edge_neg (u : rotations) (i : Fin s) (z : Places) :
    edge u i (-z) = (edge u i z)⁻¹ := by
  simp only [edge, Pi.single_neg, mul_inv_rev, inv_inv, unipotent_inv, mul_assoc]

theorem continuous_edge (u : rotations) (i : Fin s) : Continuous (edge u i) :=
  (continuous_const.mul (continuous_unipotent.comp (continuous_single i))).mul continuous_const

theorem representative_difference (u : rotations) (i : Fin s) (e f : Fin s → Bits)
    (hj : ∀ j, j ≠ i → e j = f j) :
    representative (u,e) * (representative (u,f))⁻¹ =
      edge u i (code (e i) - code (f i)) := by
  have he : codes e + -codes f = Pi.single i (code (e i) - code (f i)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [codes, sub_eq_add_neg]
    · simp [codes, h, hj _ h]
  change twist (unitAtThree u) * unipotent (codes e) *
    (twist (unitAtThree u) * unipotent (codes f))⁻¹ = _
  rw [mul_inv_rev, ← mul_assoc, mul_assoc (twist _) (unipotent _), unipotent_inv,
    ← unipotent_add, he]
  rfl

/-- All edge parameters whose image is in a given subgroup. -/
def edgePreimage (L : Subgroup (Ambient (Idx s))) (u : rotations) (i : Fin s) :
    AddSubgroup Places where
  carrier := {z | edge u i z ∈ L}
  zero_mem' := by simpa only [mem_setOf_eq, edge_zero] using L.one_mem
  add_mem' := by
    intro x y hx hy
    change edge u i (x + y) ∈ L
    rw [edge_add]
    exact L.mul_mem hx hy
  neg_mem' := by
    intro x hx
    change edge u i (-x) ∈ L
    rw [edge_neg]
    exact L.inv_mem hx

theorem dilate_mul_edge (w : Fin s → ℤ) (hw : ∑ i, w i = 0)
    (u : rotations) (i : Fin s) (z : Places) :
    dilate three w hw * edge u i z =
      edge u i ((↑(three ^ (w i - w (i + 1))) : Places) * z) * dilate three w hw := by
  have hp : (fun j => (↑(three ^ (w j - w (j + 1))) : Places) * (Pi.single i z : Fin s → Places) j) =
      Pi.single i ((↑(three ^ (w i - w (i + 1))) : Places) * z) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  unfold edge
  rw [← mul_assoc, ← mul_assoc, dilate_mul_twist, mul_assoc (twist _),
    dilate_mul_unipotent, hp, ← mul_assoc, mul_assoc, twist_inv, dilate_mul_twist,
    ← mul_assoc]

private theorem three_pow_finite (k : ℕ) (y : ℚ_[3]) :
    (↑(three ^ (k : ℤ)) : Places) * (0,y) = (0, (3 : ℚ_[3]) ^ k * y) := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val]
  ext <;> simp [three]

theorem edge_inverse_dilation (L : Subgroup (Ambient (Idx s)))
    {w : Fin s → ℤ} {hw : ∑ i, w i = 0} (hd : dilate three w hw ∈ L)
    (u : rotations) (i : Fin s) (hg : w (i + 1) < w i) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ y : ℚ_[3],
      ((0 : ℝ), 3 ^ k * y) ∈ edgePreimage L u i → ((0 : ℝ),y) ∈ edgePreimage L u i := by
  let k := (w i - w (i + 1)).toNat
  have hk : w i - w (i + 1) = (k : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  refine ⟨k, by omega, ?_⟩
  intro y hy
  change edge u i (0,3 ^ k * y) ∈ L at hy
  rw [← three_pow_finite, ← hk] at hy
  have hh := L.mul_mem (L.inv_mem hd) (L.mul_mem hy hd)
  rw [← dilate_mul_edge, inv_mul_cancel_left] at hh
  exact hh

variable [MeasurableSpace rotations] [OpensMeasurableSpace rotations]
    {μ : Measure rotations} {η : Fin s → Measure Bits} [∀ i, IsProbabilityMeasure (η i)]

/-- Concrete forcing on the arithmetic quotient. The measure on the source
is the independent product, and orbit mass is measured on its preimage. -/
theorem positive_twists_of_orbit
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (h : ∀ i, AtomlessFuture (η i))
    (L : Subgroup (Ambient (Idx s))) (hl : IsClosed (L : Set (Ambient (Idx s))))
    (g : Ambient (Idx s))
    (hb : 0 < μ.prod (Measure.pi η) {p : Model s | ∃ l : L,
      phi p = QuotientGroup.mk (l.val * g)})
    (hd : ∀ i : Fin s, ∃ (w : Fin s → ℤ) (hw : ∑ j, w j = 0),
      w 1 = 0 ∧ w (i+1) < w i ∧ diagAct w hw ∈ L) :
    0 < μ {u : rotations | ∀ i : Fin s, ∀ t : Places,
      twist (unitAtThree u) * unipotent (Pi.single i t) * (twist (unitAtThree u))⁻¹ ∈ L} := by
  haveI := countable_lattice (Idx s)
  have hc : ∀ u i, IsClosed (edgePreimage L u i : Set Places) :=
    fun u i => hl.preimage (continuous_edge u i)
  have hdiff : ∀ u i e f, representative (u,e) * (representative (u,f))⁻¹ ∈ L →
      (∀ j, j ≠ i → e j = f j) → code (e i) - code (f i) ∈ edgePreimage L u i := by
    intro u i e f he hj
    rw [representative_difference u i e f hj] at he
    exact he
  have hscale : ∀ u i, ∃ k : ℕ, k ≠ 0 ∧ ∀ y : ℚ_[3],
      ((0 : ℝ), 3 ^ k * y) ∈ edgePreimage L u i → ((0 : ℝ),y) ∈ edgePreimage L u i := by
    intro u i
    obtain ⟨w, hw, h1, hg, ha⟩ := hd i
    simp only [diagAct, h1, zpow_zero, map_one, twist_one, mul_one] at ha
    exact edge_inverse_dilation L ha u i hg
  have hf := force_planes_of_orbit hinv h continuous_representative
    (lattice (Idx s)) L hl g hb (edgePreimage L) hc hdiff hscale
  refine lt_of_lt_of_le hf (measure_mono ?_)
  intro u hu i t
  exact (edgePreimage L u i).eq_top_iff'.mp (hu i) t

/-- Infinitely many twists force every edge at once. -/
theorem infinite_twists_of_orbit [NullSingletonClass μ]
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (h : ∀ i, AtomlessFuture (η i))
    (L : Subgroup (Ambient (Idx s))) (hl : IsClosed (L : Set (Ambient (Idx s))))
    (g : Ambient (Idx s))
    (hb : 0 < μ.prod (Measure.pi η) {p : Model s | ∃ l : L,
      phi p = QuotientGroup.mk (l.val * g)})
    (hd : ∀ i : Fin s, ∃ (w : Fin s → ℤ) (hw : ∑ j, w j = 0),
      w 1 = 0 ∧ w (i+1) < w i ∧ diagAct w hw ∈ L) :
    Set.Infinite {u : rotations | ∀ i : Fin s, ∀ t : Places,
      twist (unitAtThree u) * unipotent (Pi.single i t) * (twist (unitAtThree u))⁻¹ ∈ L} :=
  fun hc => (positive_twists_of_orbit hinv h L hl g hb hd).ne' (hc.measure_zero μ)

end BinaryShift
