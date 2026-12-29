module

public import BinaryShift.Support
public import BinaryShift.Laws

@[expose] public section


/-!
# Singularity with respect to homogeneous probabilities

This proof for the cycle construction uses no analytic chart theorem. A
positive orbit forces the entire real line of the first edge, without any
hypothesis that the subgroup contains a diagonal element. For each point
of the quotient, the times when its real line hits the carrier form a null
set. Fubini then makes the carrier null for every invariant probability on
that orbit.
-/

open Filter MeasureTheory Set

noncomputable section
namespace BinaryShift
open Cycle

variable {s : ℕ} [NeZero s]

/-- Force just the real part of an edge from a positive section. Only
nonatomicity of the future is required, with no stationarity assumption. -/
private theorem real_axis_of_section {η : Measure Bits} (ha : AtomlessFuture η)
    {A : Set Bits} (hA : 0 < η A) (H : AddSubgroup Places) (hc : IsClosed (H : Set Places))
    (hd : ∀ e ∈ A, ∀ f ∈ A, code e - code f ∈ H) (t : ℝ) :
    (t, (0 : ℚ_[3])) ∈ H := by
  obtain ⟨f, hf⟩ := nonempty_of_measure_ne_zero hA.ne'
  refine force_real_axis H hc ?_ t
  intro hcount
  apply uncountable_image_of_noAtoms continuous_future.measurable (noAtoms_map_future ha) hA
  apply (hcount.image (fun z => z + future f)).mono
  rintro _ ⟨e, he, rfl⟩
  refine ⟨future e - future f, ⟨past e - past f, ?_, hd e he f hf⟩, sub_add_cancel _ _⟩
  rw [sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans (max_le (norm_past_le e) ?_)
  rw [norm_neg]
  exact norm_past_le _

variable {μ : Measure rotations} {η : Fin s → Measure Bits} [∀ i, IsProbabilityMeasure (η i)]

/-- No relationship between `L` and the acting group is assumed. -/
theorem real_edge_of_positive_orbit (i : Fin s) (ha : AtomlessFuture (η i))
    (L : Subgroup (Ambient (Idx s))) (hl : IsClosed (L : Set (Ambient (Idx s)))) (g : Ambient (Idx s))
    (hb : 0 < μ.prod (Measure.pi η) {p : Model s | ∃ l : L,
      phi p = QuotientGroup.mk (l.val * g)}) :
    ∃ u : rotations, ∀ t : ℝ, edge u i (t,0) ∈ L := by
  haveI := countable_lattice (Idx s)
  let A : lattice (Idx s) → Set (Model s) :=
    fun d => {p | representative p * (g * d.val)⁻¹ ∈ L}
  have hm : ∀ d, MeasurableSet (A d) :=
    fun d => (hl.preimage (continuous_representative.mul
      (continuous_const (y := (g * d.val)⁻¹)))).measurableSet
  have hcov : {p : Model s | ∃ l : L, phi p = QuotientGroup.mk (l.val * g)} ⊆ ⋃ d, A d := by
    rintro p ⟨l, he⟩
    let d : lattice (Idx s) := ⟨(l.val * g)⁻¹ * representative p, coset_eq.mp he.symm⟩
    have e : representative p = l.val * (g * d.val) := by
      rw [← mul_assoc]
      exact (mul_inv_cancel_left _ _).symm
    refine mem_iUnion.mpr ⟨d, ?_⟩
    change representative p * (g * d.val)⁻¹ ∈ L
    rw [e, mul_inv_cancel_right]
    exact l.property
  suffices 0 < μ {u : rotations | ∀ t : ℝ, edge u i (t,0) ∈ L} from
    nonempty_of_measure_ne_zero this.ne'
  refine positive_of_sections A hm hb hcov ?_
  intro d u hu t
  obtain ⟨f, hf, he, hj⟩ := positive_coordinate_section η i
    (measurable_prodMk_left (hm d)) hu
  refine real_axis_of_section ha hf (edgePreimage L u i)
    (hl.preimage (continuous_edge u i)) ?_ t
  intro e he' x hx
  have hx' := L.mul_mem he' (L.inv_mem hx)
  change representative (u,f e) * (g * d.val)⁻¹ *
    (representative (u,f x) * (g * d.val)⁻¹)⁻¹ ∈ L at hx'
  rw [mul_inv_rev (representative _), inv_inv, ← mul_assoc, inv_mul_cancel_right,
    representative_difference u i _ _ (hj e x), he, he] at hx'
  exact hx'

/-- The arithmetic quotient has countably many possible lifts of a
starting point. Once a lift is fixed, a single matrix entry recovers the
translation parameter up to a point of the real Cantor range. -/
theorem null_edge_times (i : Fin s) (u : rotations) (x : Space (Idx s)) :
    volume {t : ℝ | edge u i (t,0) • x ∈ carrierSet s} = 0 := by
  haveI := countable_lattice (Idx s)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let c : lattice (Idx s) → ℝ :=
    fun d => realMap (g * d.val) (i, true) (i + 1, false)
  let A : lattice (Idx s) → Set ℝ := fun d => (fun t => t + c d) ⁻¹' range future
  have hA (d) : volume (A d) = 0 :=
    (measure_preimage_add_right volume (c d) (range future)).trans volume_range_future
  refine measure_mono_null ?_ (measure_iUnion_null hA)
  rintro t ⟨p, hp⟩
  let a := edge u i (t,0)
  have he : (QuotientGroup.mk (a * g) : Space (Idx s)) = phi p := hp.symm
  let d : lattice (Idx s) := ⟨(a * g)⁻¹ * representative p, coset_eq.mp he⟩
  have hd : g * d.val = a⁻¹ * representative p := by
    change g * ((a * g)⁻¹ * representative p) = _
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  refine mem_iUnion.mpr ⟨d, ?_⟩
  have hc : c d = -t + future (p.2 i) := by
    unfold c
    rw [hd, map_mul, map_inv, real_representative, real_edge, unipotent_inv, ← unipotent_add]
    change U _ (i, true) (i + 1, false) = _
    simp
  change t + c d ∈ range future
  rw [hc, add_neg_cancel_left]
  exact mem_range_self _

variable [MeasurableSpace (Space (Idx s))] [BorelSpace (Space (Idx s))]

/-- Fubini exchanges the fixed starting point and the real parameter. -/
theorem carrier_null_of_edge_invariant (ν : Measure (Space (Idx s))) [IsFiniteMeasure ν]
    (i : Fin s) (u : rotations)
    (hi : ∀ t : ℝ, MeasurePreserving (fun x => edge u i (t,0) • x) ν ν) :
    ν (carrierSet s) = 0 := by
  let A := {p : ℝ × Space (Idx s) | edge u i (p.1,0) • p.2 ∈ carrierSet s}
  have hm : MeasurableSet A :=
    compact_carrier.measurableSet.preimage
      (((continuous_edge u i).comp (continuous_fst.prodMk continuous_const)).smul
        continuous_snd).measurable
  have hz : (volume.prod ν) A = 0 := by
    rw [Measure.prod_apply_symm hm]
    have he : (fun x => volume ((fun t => (t,x)) ⁻¹' A)) = fun _ => 0 :=
      funext (null_edge_times i u)
    rw [he, lintegral_zero]
  obtain ⟨t, ht⟩ := (Measure.measure_ae_null_of_prod_null hz).exists
  rw [← (hi t).measure_preimage compact_carrier.measurableSet.nullMeasurableSet]
  exact ht

/-- Homogeneity in the sense of Section 1. -/
def IsHomogeneous (ν : Measure (Space (Idx s))) : Prop :=
  ∃ (L : Subgroup (Ambient (Idx s))) (g : Ambient (Idx s)),
    IsClosed (L : Set (Ambient (Idx s))) ∧
    (∀ a ∈ L, MeasurePreserving (fun x => a • x) ν ν) ∧
    ν {x | ∃ l : L, x = QuotientGroup.mk (l.val * g)}ᶜ = 0

/-- An average of translates of m over a homogeneous probability on J/H. -/
def IsAverage (J : Subgroup (Ambient (Idx s))) (m ν : Measure (Space (Idx s))) : Prop :=
  ∃ H : Subgroup J, (∀ a ∈ H, MeasurePreserving (fun x => a.val • x) m m) ∧
    letI := borel (J ⧸ H)
    ∃ ρ : Measure (J ⧸ H), IsProbabilityMeasure ρ ∧
      (∀ a : J, MeasurePreserving (fun x => a • x) ρ ρ) ∧
      ∀ E : Set (Space (Idx s)), MeasurableSet E →
        ν E = ∫⁻ q : J ⧸ H, m ((fun x => q.out.val • x) ⁻¹' E) ∂ρ

/-- **Singularity against every homogeneous probability.** It suffices that
one process have nonatomic future. No assumption on the twist law is needed. -/
theorem mutuallySingular_homogeneous (ha : AtomlessFuture (η 0))
    {ν : Measure (Space (Idx s))} [IsFiniteMeasure ν] (hν : IsHomogeneous ν) :
    (μ.prod (Measure.pi η)).map phi ⟂ₘ ν := by
  obtain ⟨L, g, hl, hi, hfull⟩ := hν
  let O : Set (Space (Idx s)) := {x | ∃ l : L, x = QuotientGroup.mk (l.val * g)}
  rcases eq_zero_or_pos ((μ.prod (Measure.pi η)).map phi O) with hz | hp
  · exact Measure.MutuallySingular.mk hz hfull (by simp [O])
  rw [phi_embedding.measurableEmbedding.map_apply] at hp
  obtain ⟨u, hu⟩ := real_edge_of_positive_orbit 0 ha L hl g hp
  have hz := carrier_null_of_edge_invariant ν 0 u (fun t => hi _ (hu t))
  apply Measure.MutuallySingular.symm
  refine ⟨carrierSet s, compact_carrier.measurableSet, hz, ?_⟩
  rw [phi_embedding.measurableEmbedding.map_apply]
  simp [carrierSet]

open scoped ENNReal in
/-- Countable mixtures are also excluded. The result passes to absolutely
continuous measures, in particular to normalized restrictions. -/
theorem mutuallySingular_homogeneous_mixture (ha : AtomlessFuture (η 0))
    {ρ : Measure (Space (Idx s))} (hρ : ρ ≪ (μ.prod (Measure.pi η)).map phi)
    {I : Type*} [Countable I] (w : I → ℝ≥0∞)
    (ν : I → Measure (Space (Idx s))) [∀ i, IsFiniteMeasure (ν i)]
    (hν : ∀ i, IsHomogeneous (ν i)) :
    ρ ⟂ₘ Measure.sum (fun i => w i • ν i) := by
  refine Measure.MutuallySingular.sum_right.mpr fun i => ?_
  have h := (mutuallySingular_homogeneous (μ := μ) ha (hν i)).mono_ac
    hρ (Measure.AbsolutelyContinuous.refl _)
  exact (h.symm.smul (w i)).symm

end BinaryShift
