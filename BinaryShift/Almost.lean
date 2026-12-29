module

public import BinaryShift.Average
public import BinaryShift.Near
public import BinaryShift.Line

@[expose] public section


/-! # Singularity to almost homogeneous measures

A direct argument for this carrier bypasses the general real analytic
chart lemma of the paper. An uncountable real projection forces nullity
of the carrier, by small returns and the real line argument. This applies
both to the averaging group and to each translated homogeneous law.
-/
noncomputable section
namespace BinaryShift
open Cycle MeasureTheory Set

variable {s : ℕ} [NeZero s] [MeasurableSpace (Space (Idx s))] [BorelSpace (Space (Idx s))]

theorem null_of_uncountable_real (L : Subgroup (Ambient (Idx s)))
    (hl : IsClosed (L : Set (Ambient (Idx s))))
    (h : ¬ (realMap '' (L : Set (Ambient (Idx s)))).Countable)
    (ν : Measure (Space (Idx s))) [IsFiniteMeasure ν]
    (hi : ∀ a ∈ L, MeasurePreserving (fun x => a • x) ν ν) :
    ν (carrierSet s) = 0 := by
  by_contra hn
  exact hn (carrier_null_of_small_unipotents ν L hl hi
    (near_unipotents L h ν (pos_iff_ne_zero.mpr hn) hi))

theorem null_translate_of_uncountable_real (L : Subgroup (Ambient (Idx s)))
    (hl : IsClosed (L : Set (Ambient (Idx s))))
    (h : ¬ (realMap '' (L : Set (Ambient (Idx s)))).Countable)
    (m : Measure (Space (Idx s))) [IsFiniteMeasure m]
    (hi : ∀ a ∈ L, MeasurePreserving (fun x => a • x) m m)
    (j : Ambient (Idx s)) :
    m ((fun x => j • x) ⁻¹' carrierSet s) = 0 := by
  let H := L.comap (MulAut.conj j⁻¹).toMonoidHom
  have hc : IsClosed (H : Set (Ambient (Idx s))) := by
    have hc' : Continuous (fun x => j⁻¹ * x * (j⁻¹)⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact hl.preimage hc'
  have hu : ¬ (realMap '' (H : Set (Ambient (Idx s)))).Countable := by
    intro ht
    apply h
    apply (ht.image (MulAut.conj (realMap j)⁻¹)).mono
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨realMap (j * x * j⁻¹), ⟨_, ?_, rfl⟩, ?_⟩
    · change j⁻¹ * (j * x * j⁻¹) * (j⁻¹)⁻¹ ∈ L
      simpa [mul_assoc] using hx
    · simp [mul_assoc]
  have meas (a : Ambient (Idx s)) : Measurable (fun x : Space (Idx s) => a • x) :=
    (continuous_const_smul _).measurable
  rw [← Measure.map_apply (meas j) compact_carrier.measurableSet]
  apply null_of_uncountable_real H hc hu
  intro a ha
  change j⁻¹ * a * (j⁻¹)⁻¹ ∈ L at ha
  rw [inv_inv] at ha
  refine ⟨meas a, ?_⟩
  have he : (fun x : Space (Idx s) => a • x) ∘ (fun x => j • x) =
      (fun x => j • x) ∘ (fun x => (j⁻¹ * a * j) • x) := by
    funext x
    simp [← mul_smul, mul_assoc]
  rw [Measure.map_map (meas a) (meas j), he, ← Measure.map_map (meas j) (meas _),
    (hi _ ha).map_eq]

variable {η : Fin s → Measure Bits} [∀ i, IsProbabilityMeasure (η i)]

/-- Singularity to every average in (2), and more generally to any
invariant quotient average indexed by a subgroup of the stabilizer. -/
theorem mutuallySingular_almost (ha : AtomlessFuture (η 0))
    {ν : Measure (Space (Idx s))} [IsFiniteMeasure ν] (hν : IsAlmostHomogeneous ν) :
    (rotationLaw.prod (Measure.pi η)).map phi ⟂ₘ ν := by
  obtain ⟨m,J,hm,⟨L,g,hl,hi,hfull⟩,hj,havg⟩ := hν
  have lift (hnull : ν (carrierSet s) = 0) :
      (rotationLaw.prod (Measure.pi η)).map phi ⟂ₘ ν := by
    apply Measure.MutuallySingular.symm
    refine ⟨carrierSet s, compact_carrier.measurableSet, hnull, ?_⟩
    rw [phi_embedding.measurableEmbedding.map_apply]
    simp [carrierSet]
  by_cases hJ : (realMap '' (J : Set (Ambient (Idx s)))).Countable
  · by_cases hL : (realMap '' (L : Set (Ambient (Idx s)))).Countable
    · exact countable_projection_singular ha hJ hL g hfull havg
    · exact lift (havg.null compact_carrier.measurableSet fun j =>
        null_translate_of_uncountable_real L hl hL m hi j.val)
  · exact lift (null_of_uncountable_real J hj hJ ν fun j h => havg.invariant ⟨j,h⟩)

open scoped ENNReal in
theorem mutuallySingular_almost_mixture (ha : AtomlessFuture (η 0))
    {ρ : Measure (Space (Idx s))} (hρ : ρ ≪ (rotationLaw.prod (Measure.pi η)).map phi)
    {I : Type*} [Countable I] (w : I → ℝ≥0∞)
    (ν : I → Measure (Space (Idx s))) [∀ i, IsFiniteMeasure (ν i)]
    (hν : ∀ i, IsAlmostHomogeneous (ν i)) :
    ρ ⟂ₘ Measure.sum (fun i => w i • ν i) := by
  refine Measure.MutuallySingular.sum_right.mpr fun i => ?_
  have h := (mutuallySingular_almost ha (hν i)).mono_ac
    hρ (Measure.AbsolutelyContinuous.refl _)
  exact (h.symm.smul (w i)).symm

end BinaryShift
