module

public import BinaryShift.HalfLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section


/-!
The half-open binary circle code of §2.2. If two intercepts differ by
d in (0,1), translate them to (1-d)/2 and (1+d)/2. They are then strictly
inside opposite semicircles. An open neighbourhood of this translation
retains the separation and a dense forward orbit meets that neighbourhood.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set
open scoped Classical

abbrev Phase := AddCircle (1 : ℝ)

/-- The semicircle includes the left endpoint and excludes the right one. -/
def semicircle : Set Phase := ((↑) : ℝ → Phase) '' Ico 0 (1/2)

private theorem open_arc (a b : ℝ) :
    IsOpen (((↑) : ℝ → Phase) '' Ioo a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem measurableSet_semicircle : MeasurableSet semicircle := by
  have he : Ico (0 : ℝ) (1/2) = insert 0 (Ioo 0 (1/2)) := by
    ext x
    simp only [mem_Ico, mem_insert_iff, mem_Ioo]
    constructor
    · rintro ⟨h,h'⟩
      rcases h.eq_or_lt with he|hl
      · exact Or.inl he.symm
      · exact Or.inr ⟨hl,h'⟩
    · rintro (rfl|⟨h,h'⟩)
      · norm_num
      · exact ⟨h.le,h'⟩
  rw [semicircle, he, image_insert_eq]
  exact (open_arc _ _).measurableSet.insert _

/-- Bi-infinite itinerary starting at x with angular increment θ. -/
def circleCode (θ x : Phase) : Bits :=
  fun i => if i • θ + x ∈ semicircle then true else false

theorem measurable_circleCode (θ : Phase) : Measurable (circleCode θ) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite ((measurable_const.add measurable_id) measurableSet_semicircle)
    measurable_const measurable_const

theorem circleCode_add (θ x : Phase) (n : ℤ) :
    circleCode θ (n • θ + x) = shift n (circleCode θ x) := by
  funext i
  simp only [circleCode, shift_apply, add_smul, add_assoc]

/-- Every distinct pair of intercepts admits a nonempty open set of translations
sending the first to the first open half and the second to the second open half. -/
theorem circle_open_separation {x y : Phase} (h : x ≠ y) :
    ∃ U : Set Phase, IsOpen U ∧ U.Nonempty ∧
      ∀ a ∈ U, a + x ∈ semicircle ∧ a + y ∉ semicircle := by
  obtain ⟨d,hd,he⟩ := AddCircle.eq_coe_Ico (y-x)
  have hd0 : 0 < d := lt_of_le_of_ne hd.1 (by
    intro hz
    rw [← hz, AddCircle.coe_zero] at he
    exact h (sub_eq_zero.mp he.symm).symm)
  have hd1 := hd.2
  let V := ((↑) : ℝ → Phase) '' Ioo 0 (1/2)
  let W := ((↑) : ℝ → Phase) '' Ioo (1/2) 1
  let U := (fun a => a + x) ⁻¹' V ∩ (fun a => a + y) ⁻¹' W
  refine ⟨U, ((open_arc _ _).preimage (continuous_id.add continuous_const)).inter
    ((open_arc _ _).preimage (continuous_id.add continuous_const)), ?_, ?_⟩
  · let t := (1-d)/2
    refine ⟨(t : Phase) - x, ⟨t, ⟨by unfold t; linarith, by unfold t; linarith⟩, ?_⟩,
      ⟨t+d, ⟨by unfold t; linarith, by unfold t; linarith⟩, ?_⟩⟩
    · exact (sub_add_cancel _ _).symm
    · simp only [AddCircle.coe_add, he, sub_add_eq_add_sub, add_sub_assoc]
  · rintro a ⟨⟨t,ht,he'⟩,⟨u,hu,hu'⟩⟩
    refine ⟨⟨t, ⟨ht.1.le,ht.2⟩,he'⟩, ?_⟩
    rintro ⟨v,hv,hv'⟩
    have hu1 : u ∈ Ico (0 : ℝ) (0+1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv1 : v ∈ Ico (0 : ℝ) (0+1) := ⟨hv.1, by linarith [hv.2]⟩
    have heq : u = v := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ))
      hu1 hv1).mp (hu'.trans hv'.symm)
    linarith [hu.1, hv.2]

theorem circleCode_future_inj {θ : Phase} (hθ : DenseRange (fun n : ℕ => n • θ))
    {x y : Phase} (h : ∀ n : ℕ, circleCode θ x n = circleCode θ y n) : x = y := by
  by_contra hn
  obtain ⟨U,ho,hu,hs⟩ := circle_open_separation hn
  obtain ⟨n,hmem⟩ := hθ.exists_mem_open ho hu
  obtain ⟨hx,hy⟩ := hs _ hmem
  have he := h n
  simp [circleCode, hx, hy] at he

instance phase_probability : IsProbabilityMeasure (volume : Measure Phase) :=
  ⟨UnitAddCircle.measure_univ⟩

instance phase_noAtoms : NullSingletonClass (volume : Measure Phase) := by
  constructor
  intro x
  simpa using AddCircle.volume_closedBall (x := x) (ε := 0)

/-- Symbolic law of a uniformly random intercept. -/
def circleLaw (θ : Phase) : Measure Bits := volume.map (circleCode θ)

instance circleLaw_probability (θ : Phase) : IsProbabilityMeasure (circleLaw θ) :=
  by unfold circleLaw; infer_instance

theorem circleLaw_stationary (θ : Phase) (n : ℤ) :
    MeasurePreserving (shift n) (circleLaw θ) (circleLaw θ) := by
  refine ⟨(continuous_shift n).measurable, ?_⟩
  unfold circleLaw
  rw [Measure.map_map (continuous_shift n).measurable (measurable_circleCode θ)]
  have he : shift n ∘ circleCode θ = circleCode θ ∘ (fun x => n • θ + x) :=
    funext fun x => (circleCode_add θ x n).symm
  have hp := measurePreserving_add_left volume (n • θ)
  rw [he, ← Measure.map_map (measurable_circleCode θ) hp.measurable, hp.map_eq]

theorem circleLaw_atomless {θ : Phase} (hθ : DenseRange (fun n : ℕ => n • θ)) :
    AtomlessFuture (circleLaw θ) := by
  intro w
  have hm : MeasurableSet {e : Bits | ∀ n : ℕ, e (n : ℤ) = w n} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      (measurable_pi_apply (n : ℤ)) (measurableSet_singleton _)
  rw [circleLaw, Measure.map_apply (measurable_circleCode θ) hm]
  apply Set.Countable.measure_zero
  apply Set.Subsingleton.countable
  intro x hx y hy
  exact circleCode_future_inj hθ (fun n => (hx n).trans (hy n).symm)

end BinaryShift
