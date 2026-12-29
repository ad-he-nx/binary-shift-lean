module

public import BinaryShift.CircleCode
public import BinaryShift.Strict

@[expose] public section


/-!
The orbit closure of the half-open semicircle coding has a continuous
intercept. The closed graph keeps the intercept at boundary itineraries
where the code itself fails to be continuous.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set Topology Filter
open scoped Classical

def circleShift (θ : Phase) : Set Bits := closure (range (circleCode θ))

theorem circleCode_mem (θ x : Phase) : circleCode θ x ∈ circleShift θ :=
  subset_closure (mem_range_self _)

theorem isClosed_circleShift (θ : Phase) : IsClosed (circleShift θ) := isClosed_closure

def circleGraph (θ : Phase) : Set (Bits × Phase) :=
  closure (range fun x => (circleCode θ x, x))

private theorem circleGraph_proj (θ : Phase) :
    Prod.fst '' circleGraph θ = circleShift θ := by
  unfold circleGraph circleShift
  rw [← continuous_fst.isClosedMap.closure_image_eq_of_continuous continuous_fst, ← range_comp]
  rfl

theorem circleGraph_exists (θ : Phase) {e : Bits} (he : e ∈ circleShift θ) :
    ∃ x, (e, x) ∈ circleGraph θ := by
  rw [← circleGraph_proj θ] at he
  obtain ⟨⟨a,x⟩,h,rfl⟩ := he
  exact ⟨x,h⟩

/-- On the subshift this is the unique limiting intercept. -/
def intercept (θ : Phase) (e : Bits) : Phase :=
  if h : e ∈ circleShift θ then (circleGraph_exists θ h).choose else 0

private theorem intercept_mem_graph (θ : Phase) {e : Bits} (he : e ∈ circleShift θ) :
    (e, intercept θ e) ∈ circleGraph θ := by
  rw [intercept, dif_pos he]
  exact (circleGraph_exists θ he).choose_spec

private theorem circleGraph_bit {θ x : Phase} {e : Bits} (h : (e,x) ∈ circleGraph θ)
    (i : ℤ) (b : Bool) (hu : ∀ᶠ u in 𝓝 x, circleCode θ u i = b) : e i = b := by
  have hp : ∀ᶠ p : Bits × Phase in 𝓝 (e,x), p.1 i = e i :=
    (((continuous_apply i).comp continuous_fst).tendsto (e,x))
      ((isOpen_discrete {e i}).mem_nhds rfl)
  have hq : ∀ᶠ p : Bits × Phase in 𝓝 (e,x), circleCode θ p.2 i = b :=
    (continuous_snd.tendsto (e,x)).eventually hu
  obtain ⟨_,⟨z,rfl⟩,h₁,h₂⟩ :=
    ((mem_closure_iff_frequently.mp h).and_eventually (hp.and hq)).exists
  exact h₁.symm.trans h₂

private theorem circleGraph_unique (θ : Phase) (hd : DenseRange (fun n : ℕ => n • θ))
    {e : Bits} {x y : Phase} (hx : (e, x) ∈ circleGraph θ) (hy : (e, y) ∈ circleGraph θ) :
    x = y := by
  by_contra hn
  obtain ⟨U,ho,hu,hs⟩ := circle_open_separation hn
  obtain ⟨n,hn⟩ := hd.exists_mem_open ho hu
  have hk : (n : ℤ) • θ ∈ U := by simpa using hn
  have hnear (z : Phase) : ∀ᶠ u in 𝓝 z, (n : ℤ) • θ + u - z ∈ U :=
    (((continuous_const.add continuous_id).sub continuous_const).tendsto z)
      (ho.mem_nhds (by simpa using hk))
  have he : e n = true := by
    apply circleGraph_bit hx
    filter_upwards [hnear x] with u hu
    have hm := (hs _ hu).1
    rw [sub_add_cancel] at hm
    exact if_pos hm
  have hf : e n = false := by
    apply circleGraph_bit hy
    filter_upwards [hnear y] with u hu
    have hm := (hs _ hu).2
    rw [sub_add_cancel] at hm
    exact if_neg hm
  exact Bool.noConfusion (he.symm.trans hf)

theorem intercept_circleCode (θ : Phase) (hd : DenseRange (fun n : ℕ => n • θ)) (x : Phase) :
    intercept θ (circleCode θ x) = x :=
  circleGraph_unique θ hd (intercept_mem_graph θ (circleCode_mem θ x))
    (subset_closure ⟨x, rfl⟩)

theorem continuousOn_intercept (θ : Phase) (hd : DenseRange (fun n : ℕ => n • θ)) :
    ContinuousOn (intercept θ) (circleShift θ) := by
  rw [continuousOn_iff_continuous_restrict, continuous_iff_isClosed]
  intro s hs
  have he : (circleShift θ).domRestrict (intercept θ) ⁻¹' s =
      Subtype.val ⁻¹' (Prod.fst '' (circleGraph θ ∩ Prod.snd ⁻¹' s)) := by
    ext ⟨e,he⟩
    constructor
    · intro h
      exact ⟨(e,_), ⟨intercept_mem_graph θ he, h⟩, rfl⟩
    · rintro ⟨⟨a,x⟩,⟨ha,hx⟩,hae⟩
      change a = e at hae
      subst a
      change intercept θ e ∈ s
      rw [circleGraph_unique θ hd (intercept_mem_graph θ he) ha]
      exact hx
  rw [he]
  exact (continuous_fst.isClosedMap _ (isClosed_closure.inter
    (hs.preimage continuous_snd))).preimage continuous_subtypeVal

theorem measurable_intercept (θ : Phase) (hd : DenseRange (fun n : ℕ => n • θ)) :
    Measurable (intercept θ) := by
  have he : (circleShift θ).piecewise (intercept θ) (fun _ => 0) = intercept θ := by
    funext e
    by_cases h : e ∈ circleShift θ
    · exact piecewise_eq_of_mem _ _ _ h
    · simp [Set.piecewise,h,intercept]
  rw [← he]
  exact (continuousOn_intercept θ hd).measurable_piecewise continuousOn_const
    (isClosed_circleShift θ).measurableSet

private theorem circleGraph_shift (θ : Phase) {e : Bits} {x : Phase}
    (h : (e,x) ∈ circleGraph θ) (k : ℤ) : (shift k e, k • θ + x) ∈ circleGraph θ := by
  let f : Bits × Phase → Bits × Phase := fun p => (shift k p.1, k • θ + p.2)
  have hf : Continuous f :=
    ((continuous_shift k).comp continuous_fst).prodMk (continuous_const.add continuous_snd)
  refine closure_mono ?_ (image_closure_subset_closure_image hf ⟨(e,x),h,rfl⟩)
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  exact ⟨k • θ + y, Prod.ext (circleCode_add θ y k) rfl⟩

theorem shift_mem_circleShift (θ : Phase) {e : Bits} (he : e ∈ circleShift θ) (k : ℤ) :
    shift k e ∈ circleShift θ := by
  rw [← circleGraph_proj θ]
  exact ⟨_, circleGraph_shift θ (intercept_mem_graph θ he) k, rfl⟩

theorem intercept_shift (θ : Phase) (hd : DenseRange (fun n : ℕ => n • θ)) {e : Bits}
    (he : e ∈ circleShift θ) (k : ℤ) :
    intercept θ (shift k e) = k • θ + intercept θ e :=
  circleGraph_unique θ hd (intercept_mem_graph θ (shift_mem_circleShift θ he k))
    (circleGraph_shift θ (intercept_mem_graph θ he) k)

/-- Exactly the intercepts at which some digit meets an endpoint. -/
def boundarySet (θ : Phase) : Set Phase :=
  range (fun i : ℤ => -(i • θ)) ∪ range (fun i : ℤ => ((1/2 : ℝ) : Phase) - i • θ)

theorem boundarySet_countable (θ : Phase) : (boundarySet θ).Countable :=
  (countable_range _).union (countable_range _)

private theorem semicircle_lift {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    (p : Phase) ∈ semicircle ↔ p < 1 / 2 := by
  constructor
  · rintro ⟨q,hq,h⟩
    have hq' : q ∈ Ico (0 : ℝ) (0+1) := ⟨hq.1, by linarith [hq.2]⟩
    have hp' : p ∈ Ico (0 : ℝ) (0+1) := by simpa using hp
    have hqp : q = p := (AddCircle.coe_eq_coe_iff_of_mem_Ico hq' hp').mp h
    exact hqp ▸ hq.2
  · exact fun h => ⟨p, ⟨hp.1, h⟩, rfl⟩

private theorem semicircle_regular (z : Phase) (h0 : z ≠ 0)
    (hh : z ≠ ((1/2 : ℝ) : Phase)) :
    ∀ᶠ u in 𝓝 z, (u ∈ semicircle ↔ z ∈ semicircle) := by
  obtain ⟨p,hp,rfl⟩ := AddCircle.eq_coe_Ico z
  have hp0 : 0 < p := hp.1.lt_of_ne (by intro h; exact h0 (by rw [← h, AddCircle.coe_zero]))
  have hph : p ≠ 1/2 := fun h => hh (congrArg (fun u : ℝ => (u : Phase)) h)
  have he : ∀ᶠ u in 𝓝 p, (u < 1/2 ↔ p < 1/2) := by
    rcases lt_or_gt_of_ne hph with h|h
    · filter_upwards [Iio_mem_nhds h] with u hu
      exact iff_of_true hu h
    · filter_upwards [Ioi_mem_nhds h] with u hu
      exact iff_of_false (not_lt.mpr (le_of_lt hu)) h.not_gt
  have hq : IsOpenMap ((↑) : ℝ → Phase) := QuotientAddGroup.isOpenMap_coe
  filter_upwards [hq.image_mem_nhds ((Ioo_mem_nhds hp0 hp.2 : Ioo (0 : ℝ) 1 ∈ 𝓝 p)
    |> fun h => inter_mem h he)] with u hu
  obtain ⟨q,⟨⟨hq0,hq1⟩,heq⟩,rfl⟩ := hu
  rw [semicircle_lift ⟨hq0.le,hq1⟩, semicircle_lift hp]
  exact heq

theorem circleCode_intercept (θ : Phase) {e : Bits} (he : e ∈ circleShift θ)
    (hx : intercept θ e ∉ boundarySet θ) : circleCode θ (intercept θ e) = e := by
  funext i
  have h0 : i • θ + intercept θ e ≠ 0 := by
    intro h
    exact hx (Or.inl ⟨i, (eq_neg_of_add_eq_zero_right h).symm⟩)
  have hh : i • θ + intercept θ e ≠ ((1/2 : ℝ) : Phase) := by
    intro h
    exact hx (Or.inr ⟨i, by simp only [← h, add_sub_cancel_left]⟩)
  symm
  apply circleGraph_bit (intercept_mem_graph θ he)
  have ht : Tendsto (fun u => i • θ + u) (𝓝 (intercept θ e)) (𝓝 (i • θ + intercept θ e)) :=
    (continuous_const.add continuous_id).tendsto _
  filter_upwards [ht.eventually (semicircle_regular _ h0 hh)] with u hu
  simp only [circleCode, hu]

private theorem semicircle_right (z : Phase) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (z + (t : Phase) ∈ semicircle ↔ z ∈ semicircle) := by
  obtain ⟨p,hp,rfl⟩ := AddCircle.eq_coe_Ico z
  have hp0 : 0 ≤ p := hp.1
  have hp1 : p < 1 := hp.2
  by_cases h : p < 1/2
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with t ht
    have hu : p+t < 1/2 := by linarith [ht.2]
    rw [← AddCircle.coe_add, semicircle_lift ⟨by linarith [ht.1], by linarith⟩,
      semicircle_lift hp]
    exact iff_of_true hu h
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hp1)] with t ht
    rw [← AddCircle.coe_add, semicircle_lift ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      semicircle_lift hp]
    exact iff_of_false (by linarith [ht.1]) h

/-- Approaching from the right recovers the actual half-open convention,
including all endpoint digits. -/
theorem circleCode_right (θ x : Phase) :
    Tendsto (fun t : ℝ => circleCode θ (x + (t : Phase))) (𝓝[>] 0) (𝓝 (circleCode θ x)) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [semicircle_right (i • θ + x)] with t ht
  simp only [circleCode, ← add_assoc, ht]

theorem circleLaw_open_pos (θ : Phase) {U : Set Bits} (ho : IsOpen U)
    (hne : (U ∩ circleShift θ).Nonempty) : 0 < circleLaw θ U := by
  obtain ⟨e,he,hcl⟩ := hne
  obtain ⟨_,hx,⟨x,rfl⟩⟩ := mem_closure_iff.mp hcl U ho he
  obtain ⟨δ,hδ,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (circleCode_right θ x (ho.mem_nhds hx))
  rw [circleLaw, Measure.map_apply (measurable_circleCode θ) ho.measurableSet]
  have hq : IsOpenMap ((↑) : ℝ → Phase) := QuotientAddGroup.isOpenMap_coe
  have h := (isOpenMap_add_left x).comp hq
  apply lt_of_lt_of_le ((h _ (isOpen_Ioo (a := 0) (b := δ))).measure_pos volume
    ((nonempty_Ioo.mpr hδ).image _))
  apply measure_mono
  rintro _ ⟨t,ht,rfl⟩
  exact hi ht

theorem circleLaw_ae_mem (θ : Phase) : ∀ᵐ e ∂circleLaw θ, e ∈ circleShift θ :=
  (ae_map_iff (measurable_circleCode θ).aemeasurable
    (isClosed_circleShift θ).measurableSet).mpr (ae_of_all _ (circleCode_mem θ))

theorem circleLaw_support (θ : Phase) : (circleLaw θ).support = circleShift θ := by
  refine Subset.antisymm
    (Measure.support_subset_of_isClosed (isClosed_circleShift θ) (circleLaw_ae_mem θ)) ?_
  rw [Measure.support_eq_forall_isOpen]
  exact fun e he U hu ho => circleLaw_open_pos θ ho ⟨e,hu,he⟩

theorem intercept_surjOn (θ : Phase) (hd : DenseRange (fun n : ℕ => n • θ)) :
    SurjOn (intercept θ) (circleShift θ) univ :=
  fun x _ => ⟨circleCode θ x, circleCode_mem _ _, intercept_circleCode θ hd x⟩

theorem intercept_injOn (θ : Phase) :
    InjOn (intercept θ) (circleShift θ \ intercept θ ⁻¹' boundarySet θ) := by
  intro e he f hf h
  exact (circleCode_intercept θ he.1 he.2).symm.trans
    ((congrArg (circleCode θ) h).trans (circleCode_intercept θ hf.1 hf.2))

/-- The subshift is minimal and carries exactly one shift-invariant probability. -/
theorem circleLaw_strict (θ : Phase) (hd : DenseRange (fun n : ℕ => n • θ)) :
    StrictLaw shift (circleLaw θ) := by
  have hd' : DenseRange (fun k : ℤ => k • θ) := by
    refine Dense.mono ?_ hd
    rintro _ ⟨n,rfl⟩
    exact ⟨n, by simp⟩
  have hf : MeasurePreserving (circleCode θ) volume (circleLaw θ) :=
    ⟨measurable_circleCode θ,rfl⟩
  refine strictLaw_of_translation hd' hf (measurable_intercept θ hd) ?_ ?_
    (circleLaw_stationary θ) ?_ ?_
  · rw [circleLaw_support]
    exact continuousOn_intercept θ hd
  · rw [circleLaw_support]
    have hn : ∀ᵐ x ∂(volume : Measure Phase), x ∉ boundarySet θ := by
      rw [ae_iff]
      simpa using (boundarySet_countable θ).measure_zero volume
    filter_upwards [hn] with x hx
    rintro e he rfl
    exact circleCode_intercept θ he hx
  · rw [circleLaw_support]
    exact fun k _ he => shift_mem_circleShift θ he k
  · rw [circleLaw_support]
    exact fun k _ he => intercept_shift θ hd he k

end BinaryShift
