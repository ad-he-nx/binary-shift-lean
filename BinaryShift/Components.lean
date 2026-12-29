module

public import BinaryShift.Obstruction
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section


/-! # Finite-index ergodic components

Every positive invariant set has mass at least the reciprocal of the index.
Consequently every positive invariant set contains an invariant atom. The
normalized restrictions to the atoms are absolutely continuous.
-/
noncomputable section
namespace BinaryShift
open MeasureTheory Set
open scoped ENNReal

variable {r : ℕ}

abbrev K (r : ℕ) := carrierSet (r+3)
def translate (a : Parameters r) := onCarrier (weights a)

theorem translate_mul (a b : Parameters r) (x : K r) :
    translate (a*b) x = translate a (translate b x) := by
  apply Subtype.ext
  unfold translate
  rw [onCarrier_val _ (weights_zero _), onCarrier_val _ (weights_zero _),
    onCarrier_val _ (weights_zero _)]
  change acting r (a*b) • x.val = acting r a • (acting r b • x.val)
  rw [map_mul, mul_smul]

@[simp] theorem translate_one (x : K r) : translate 1 x = x := by
  apply Subtype.ext
  unfold translate
  rw [onCarrier_val _ (weights_zero _)]
  change (acting r 1) • x.val = x.val
  rw [map_one, one_smul]

def Stable (A : Subgroup (Parameters r)) (S : Set (K r)) : Prop :=
  ∀ a ∈ A, (translate a) ⁻¹' S = S

def JointlyErgodic (μ : Measure (K r)) : Prop :=
  (∀ a, MeasurePreserving (translate a) μ μ) ∧
   ∀ S : Set (K r), MeasurableSet S → (∀ a, (translate a) ⁻¹' S = S) →
     μ S = 0 ∨ μ Sᶜ = 0

def InvariantAtom (μ : Measure (K r)) (A : Subgroup (Parameters r)) (S : Set (K r)) : Prop :=
  MeasurableSet S ∧ Stable A S ∧ 0 < μ S ∧
    ∀ T : Set (K r), MeasurableSet T → Stable A T → μ (S ∩ T) = 0 ∨ μ (S ∩ Tᶜ) = 0

variable {μ : Measure (K r)} [IsProbabilityMeasure μ] {A : Subgroup (Parameters r)}
  [A.FiniteIndex] {S : Set (K r)}

omit [IsProbabilityMeasure μ] in
/-- The coset translates cover a conull set by ergodicity. -/
theorem translates_cover (he : JointlyErgodic μ) (hm : MeasurableSet S)
    (hi : Stable A S) (hp : 0 < μ S) :
    μ (⋃ q : Parameters r ⧸ A, translate q.out ⁻¹' S)ᶜ = 0 := by
  let V := ⋃ a : Parameters r, translate a ⁻¹' S
  have hc : V = ⋃ q : Parameters r ⧸ A, translate q.out ⁻¹' S := by
    refine le_antisymm (iUnion_subset fun a => ?_) (iUnion_subset fun q =>
      subset_iUnion (fun a => translate a ⁻¹' S) q.out)
    apply subset_iUnion_of_subset (QuotientGroup.mk a)
    obtain ⟨b,hb⟩ := QuotientGroup.mk_out_eq_mul (s := A) a
    rw [hb, mul_comm, show translate (b.val * a) = translate b.val ∘ translate a from
      funext (translate_mul _ _), preimage_comp, hi b.val b.property]
  have hmV : MeasurableSet V := by
    rw [hc]
    exact MeasurableSet.iUnion fun q => (he.1 _).measurable hm
  have hv (b : Parameters r) : translate b ⁻¹' V = V := by
    ext x
    simp only [V, mem_preimage, mem_iUnion, ← translate_mul]
    exact ⟨fun ⟨a,h⟩ => ⟨a*b,h⟩, fun ⟨a,h⟩ => ⟨a*b⁻¹, by simpa using h⟩⟩
  have sub : S ⊆ V := fun x hx => mem_iUnion.mpr ⟨1, by simpa using hx⟩
  rw [← hc]
  exact (he.2 V hmV hv).resolve_left (hp.trans_le (measure_mono sub)).ne'

theorem finite_index_mass (he : JointlyErgodic μ) (hm : MeasurableSet S)
    (hi : Stable A S) (hp : 0 < μ S) : 1 ≤ A.index * μ.real S := by
  letI := Fintype.ofFinite (Parameters r ⧸ A)
  let V := fun q : Parameters r ⧸ A => translate q.out ⁻¹' S
  have hc : μ.real (⋃ q, V q)ᶜ = 0 := by
    rw [Measure.real, translates_cover he hm hi hp, ENNReal.toReal_zero]
  have hV : MeasurableSet (⋃ q, V q) := MeasurableSet.iUnion fun _ => (he.1 _).measurable hm
  have hu := measureReal_add_measureReal_compl (μ := μ) hV
  rw [hc, add_zero, probReal_univ] at hu
  have hv (q) : μ.real (V q) = μ.real S := by
    exact congrArg ENNReal.toReal ((he.1 _).measure_preimage hm.nullMeasurableSet)
  have h := measureReal_iUnion_fintype_le (μ := μ) V
  simp only [hu, hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rwa [Subgroup.index_eq_card, Nat.card_eq_fintype_card]

theorem contains_atom (he : JointlyErgodic μ) (hm : MeasurableSet S) (hi : Stable A S)
    (hp : 0 < μ S) : ∃ T ⊆ S, InvariantAtom μ A T := by
  obtain ⟨n,hn⟩ := exists_nat_gt (A.index * μ.real S)
  induction n generalizing S with
  | zero =>
    have h := finite_index_mass he hm hi hp
    norm_num at hn
    linarith
  | succ n ih =>
    by_cases h : InvariantAtom μ A S
    · exact ⟨S, Subset.rfl, h⟩
    unfold InvariantAtom at h
    simp only [hm, hi, hp, true_and] at h
    push_neg at h
    obtain ⟨T,ht,ht',h₁,h₂⟩ := h
    have ha : Stable A (S ∩ T) := fun a ha => by
      rw [preimage_inter, hi a ha, ht' a ha]
    have hb : Stable A (S ∩ Tᶜ) := fun a ha => by
      rw [preimage_inter, preimage_compl, hi a ha, ht' a ha]
    have hmin := finite_index_mass he (hm.inter ht.compl) hb (pos_iff_ne_zero.mpr h₂)
    have hsum : μ.real (S ∩ T) + μ.real (S ∩ Tᶜ) = μ.real S :=
      measureReal_inter_add_diff ht
    have hlt : A.index * μ.real (S ∩ T) < n := by
      rw [Nat.cast_succ] at hn
      rw [← hsum, mul_add] at hn
      linarith
    obtain ⟨W,hw,hw'⟩ := ih (hm.inter ht) ha (pos_iff_ne_zero.mpr h₁) hlt
    exact ⟨W,hw.trans inter_subset_left,hw'⟩

def component (μ : Measure (K r)) (S : Set (K r)) : Measure (K r) :=
  (μ S)⁻¹ • μ.restrict S

omit [IsProbabilityMeasure μ] in
theorem component_ac : component μ S ≪ μ := by
  intro T ht
  rw [component, Measure.smul_apply, smul_eq_mul, Measure.restrict_le_self.absolutelyContinuous ht, mul_zero]

omit [A.FiniteIndex] in
theorem component_ergodic (he : JointlyErgodic μ) (hat : InvariantAtom μ A S) :
    IsProbabilityMeasure (component μ S) ∧
    (∀ a ∈ A, MeasurePreserving (translate a) (component μ S) (component μ S)) ∧
    ∀ T, MeasurableSet T → Stable A T →
      component μ S T = 0 ∨ component μ S Tᶜ = 0 := by
  obtain ⟨hm,hi,hp,h⟩ := hat
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [component, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hp.ne' (measure_ne_top μ S)]
  · intro a ha
    have H := (he.1 a).restrict_preimage hm
    rw [hi a ha] at H
    exact H.smul_measure _
  · intro T ht hs
    rw [component, Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply ht,
      Measure.restrict_apply ht.compl, inter_comm T, inter_comm Tᶜ]
    rcases h T ht hs with hz | hz
    · exact Or.inl (by simp [hz])
    · exact Or.inr (by simp [hz])

/-- Finitely many translates of one invariant atom cover almost every point. -/
theorem finite_component_cover (he : JointlyErgodic μ)
    (A : Subgroup (Parameters r)) [A.FiniteIndex] :
    ∃ T, InvariantAtom μ A T ∧ μ (⋃ q : Parameters r ⧸ A, translate q.out ⁻¹' T)ᶜ = 0 := by
  obtain ⟨T,_,ht⟩ := contains_atom he (S := univ) (A := A) MeasurableSet.univ
    (fun _ _ => preimage_univ) (by simp)
  exact ⟨T, ht, translates_cover he ht.1 ht.2.1 ht.2.2.1⟩

end BinaryShift
