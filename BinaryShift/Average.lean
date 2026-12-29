module

public import BinaryShift.Homogeneous
public import BinaryShift.Obstruction

@[expose] public section


/-! # The invariant average (2)

The indexing subgroup is allowed to be any subgroup of the stabilizer.
The integral is consequently independent of the chosen coset representatives.
-/
noncomputable section
namespace BinaryShift
open Cycle MeasureTheory Set
open scoped ENNReal

variable {s : ℕ} [NeZero s] [MeasurableSpace (Space (Idx s))] [BorelSpace (Space (Idx s))]

/-- Almost homogeneous as in §1. Taking H equal to the full stabilizer
in J gives the precise indexing space in (2). -/
def IsAlmostHomogeneous (ν : Measure (Space (Idx s))) : Prop :=
  ∃ (m : Measure (Space (Idx s))) (J : Subgroup (Ambient (Idx s))),
    IsProbabilityMeasure m ∧ IsHomogeneous m ∧
    IsClosed (J : Set (Ambient (Idx s))) ∧ IsAverage J m ν

variable {J : Subgroup (Ambient (Idx s))} {m ν : Measure (Space (Idx s))}

omit [NeZero s] [BorelSpace (Space (Idx s))] in
theorem IsAverage.null (h : IsAverage J m ν) {E : Set (Space (Idx s))}
    (he : MeasurableSet E) (hz : ∀ a : J, m ((fun x => a.val • x) ⁻¹' E) = 0) : ν E = 0 := by
  obtain ⟨H,_,ρ,_,_,ha⟩ := h
  letI := borel (J ⧸ H)
  rw [ha E he]
  simp [hz]

omit [NeZero s] in
theorem IsAverage.invariant (h : IsAverage J m ν) (a : J) :
    MeasurePreserving (fun x => a.val • x) ν ν := by
  obtain ⟨H,hs,ρ,_,hi,ha⟩ := h
  letI := borel (J ⧸ H)
  haveI : BorelSpace (J ⧸ H) := ⟨rfl⟩
  have hh := (continuous_const_smul a.val (T := Space (Idx s))).measurable
  refine ⟨hh, Measure.ext fun E he => ?_⟩
  rw [Measure.map_apply hh he, ha _ (hh he), ha E he]
  let F : J ⧸ H → ℝ≥0∞ := fun q => m ((fun x => q.out.val • x) ⁻¹' E)
  have hme : MeasurableEmbedding (fun q : J ⧸ H => a • q) :=
    (Homeomorph.smul a).measurableEmbedding
  refine Eq.trans ?_ ((hi a).lintegral_comp_emb hme F)
  apply lintegral_congr
  intro q
  have ho : (a • q).out⁻¹ * (a * q.out) ∈ H := by
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.out_eq']
    exact (MulAction.Quotient.mk_smul_out H a q).symm
  let z := (a • q).out⁻¹ * (a * q.out)
  unfold F
  have hm := (hs z ho).measure_preimage
    ((continuous_const_smul (a • q).out.val (T := Space (Idx s))).measurable he).nullMeasurableSet
  refine Eq.trans ?_ hm
  congr 1
  ext x
  simp only [Set.mem_preimage, ← mul_smul, ← Subgroup.coe_mul, z, mul_inv_cancel_left]

end BinaryShift

namespace BinaryShift
open Cycle MeasureTheory Set

variable {s : ℕ} [NeZero s] [MeasurableSpace (Space (Idx s))] [BorelSpace (Space (Idx s))]
  {m ν : Measure (Space (Idx s))} {η : Fin s → Measure Bits} [∀ i, IsProbabilityMeasure (η i)]

/-- Countable real projections of both averaging groups give only countably
many possible values of the real entry, including every lattice lift. -/
theorem countable_projection_singular (ha : AtomlessFuture (η 0))
    {J L : Subgroup (Ambient (Idx s))}
    (hj : (realMap '' (J : Set (Ambient (Idx s)))).Countable)
    (hl : (realMap '' (L : Set (Ambient (Idx s)))).Countable)
    (g : Ambient (Idx s)) (hm : m (orbit L g)ᶜ = 0) (hν : IsAverage J m ν) :
    (rotationLaw.prod (Measure.pi η)).map phi ⟂ₘ ν := by
  let I := (realMap '' (J : Set (Ambient (Idx s)))) ×
    (realMap '' (L : Set (Ambient (Idx s)))) × lattice (Idx s)
  haveI := countable_lattice (Idx s)
  haveI := hj.to_subtype
  haveI := hl.to_subtype
  let d : I → ℝ := fun i =>
    (i.1.val * (i.2.1.val * realMap g) * realMap i.2.2.val) (0,true) (0+1,false)
  have hd : (range d).Countable := countable_range d
  let f : Model s → ℝ := fun p => future (p.2 0)
  have hf : MeasurePreserving f (rotationLaw.prod (Measure.pi η)) ((η 0).map future) :=
    (continuous_future.measurable.measurePreserving _).comp
      (measurePreserving_modelCoordinate rotationLaw η 0)
  let E := f ⁻¹' (range d)ᶜ
  have he : MeasurableSet E := hf.measurable hd.measurableSet.compl
  apply Measure.MutuallySingular.symm
  refine ⟨phi '' E, phi_embedding.measurableEmbedding.measurableSet_image' he, ?_, ?_⟩
  · apply hν.null (phi_embedding.measurableEmbedding.measurableSet_image' he)
    intro a
    refine measure_mono_null ?_ hm
    rintro y ⟨p,hp,hpy⟩ ⟨l,rfl⟩
    have hg : (QuotientGroup.mk (a.val * (l.val * g)) : Space (Idx s)) = phi p := hpy.symm
    let b : lattice (Idx s) := ⟨_, coset_eq.mp hg⟩
    let i : I := (⟨realMap a.val, a.val, a.property, rfl⟩,
      ⟨realMap l.val, l.val, l.property, rfl⟩, b)
    apply hp
    refine ⟨i, ?_⟩
    change (realMap a.val * (realMap l.val * realMap g) * realMap b.val)
      (0,true) (0+1,false) = _
    have hb : a.val * (l.val * g) * b.val = representative p := mul_inv_cancel_left _ _
    rw [← map_mul, ← map_mul, ← map_mul, hb, real_representative]
    exact U_entry _ 0
  · haveI := noAtoms_map_future ha
    rw [phi_embedding.measurableEmbedding.map_apply, preimage_compl,
      preimage_image_eq _ phi_injective]
    unfold E
    rw [← preimage_compl, compl_compl, hf.measure_preimage hd.measurableSet.nullMeasurableSet]
    exact hd.measure_zero _

end BinaryShift
