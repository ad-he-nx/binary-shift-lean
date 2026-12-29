module

public import BinaryShift.Code
public import BinaryShift.Section
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section


/-!
Product sections and positive orbits (§2.3).

For a positive orbit, lift to one of countably many translates, then disintegrate
the finite product one coordinate at a time. The same positive set of twists
works for every edge. The group-theoretic inputs at an edge are stated as
identities about representatives and a dilation condition.
-/

open MeasureTheory Set

namespace BinaryShift

/-- A positive, measurable subset of a finite product has a positive section
in any prescribed coordinate. The witness function fixes all other coordinates. -/
theorem positive_coordinate_section {s : ℕ} (η : Fin s → Measure Bits)
    [∀ i, IsProbabilityMeasure (η i)] (i : Fin s)
    {A : Set (Fin s → Bits)} (hm : MeasurableSet A) (ha : 0 < Measure.pi η A) :
    ∃ f : Bits → Fin s → Bits, 0 < η i (f ⁻¹' A) ∧ (∀ e, f e i = e) ∧
      ∀ e e' j, j ≠ i → f e j = f e' j := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ n =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Bits) i
    have hu := (measurePreserving_piFinSuccAbove η i).symm
    rw [← hu.measure_preimage hm.nullMeasurableSet,
        Measure.prod_apply_symm (hu.measurable hm)] at ha
    obtain ⟨v,hv⟩ : ∃ v : Fin n → Bits, 0 < η i {e | E.symm (e,v) ∈ A} := by
      by_contra! h
      have hz : (fun v : Fin n → Bits => η i {e | E.symm (e,v) ∈ A}) = fun _ => 0 :=
        funext fun v => le_zero_iff.mp (h v)
      exact ha.ne' ((congrArg (fun g => ∫⁻ v, g v ∂Measure.pi (fun j => η (i.succAbove j)))
        hz).trans lintegral_zero)
    refine ⟨fun e => E.symm (e,v), hv, ?_, ?_⟩
    · intro e
      simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same]
    · intro e e' j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_succAbove]

/-- Countable lifting followed by Fubini. Any property forced by a positive
section of a single member of the cover holds on a positive set of parameters. -/
theorem positive_of_sections {U X D : Type*} [MeasurableSpace U] [MeasurableSpace X]
    [Countable D] {μ : Measure U} {ν : Measure X}
    (A : D → Set (U × X)) (hm : ∀ d, MeasurableSet (A d))
    {B : Set (U × X)} (hb : 0 < μ.prod ν B) (hcover : B ⊆ ⋃ d, A d)
    {P : U → Prop} (hp : ∀ d u, 0 < ν (Prod.mk u ⁻¹' A d) → P u) :
    0 < μ {u | P u} := by
  rw [pos_iff_ne_zero]
  intro hz
  apply hb.ne'
  refine measure_mono_null hcover (measure_iUnion_null fun d => ?_)
  refine Measure.measure_prod_null_of_ae_null (hm d) (ae_iff.mpr ?_)
  exact measure_mono_null (fun u hu => hp d u (pos_iff_ne_zero.mpr hu)) hz

variable {s : ℕ} {U : Type*} [MeasurableSpace U]
variable {μ : Measure U} {η : Fin s → Measure Bits} [∀ i, IsProbabilityMeasure (η i)]

/-- A positive countable union of representative sets forces every edge plane
for a positive set of common twists. -/
theorem force_planes_of_cover
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (h : ∀ i, AtomlessFuture (η i))
    {D : Type*} [Countable D] (A : D → Set (U × (Fin s → Bits)))
    (hm : ∀ d, MeasurableSet (A d))
    {B : Set (U × (Fin s → Bits))} (hb : 0 < μ.prod (Measure.pi η) B)
    (hcover : B ⊆ ⋃ d, A d)
    (H : U → Fin s → AddSubgroup Places) (hc : ∀ u i, IsClosed (H u i : Set Places))
    (hdiff : ∀ d u i e f, (u,e) ∈ A d → (u,f) ∈ A d →
      (∀ j, j ≠ i → e j = f j) → code (e i) - code (f i) ∈ H u i)
    (hd : ∀ u i, ∃ k : ℕ, k ≠ 0 ∧
      ∀ y : ℚ_[3], ((0 : ℝ), 3 ^ k * y) ∈ H u i → ((0 : ℝ),y) ∈ H u i) :
    0 < μ {u | ∀ i, H u i = ⊤} := by
  refine positive_of_sections A hm hb hcover ?_
  intro d u hu i
  obtain ⟨f, hf, he, hj⟩ := positive_coordinate_section η i
    (measurable_prodMk_left (hm d)) hu
  obtain ⟨k, hk, hscale⟩ := hd u i
  refine force_plane_of_section (hinv i) (h i) hf (H u i) (hc u i) ?_ hk hscale
  intro e he' x hx
  have hh := hdiff d u i (f e) (f x) he' hx (hj e x)
  rw [he, he] at hh
  exact hh

section Orbit

variable [TopologicalSpace U] [OpensMeasurableSpace U]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Lift an orbit in a quotient. The same lattice element is used for
the two representatives in each difference. -/
theorem force_planes_of_orbit
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (h : ∀ i, AtomlessFuture (η i))
    {rep : U × (Fin s → Bits) → G} (hr : Continuous rep)
    (Γ L : Subgroup G) [Countable Γ] (hl : IsClosed (L : Set G)) (g : G)
    (hb : 0 < μ.prod (Measure.pi η) {p | ∃ l : L,
      (QuotientGroup.mk (rep p) : G ⧸ Γ) = QuotientGroup.mk (l.val * g)})
    (H : U → Fin s → AddSubgroup Places) (hc : ∀ u i, IsClosed (H u i : Set Places))
    (hdiff : ∀ u i e f, rep (u,e) * (rep (u,f))⁻¹ ∈ L →
      (∀ j, j ≠ i → e j = f j) → code (e i) - code (f i) ∈ H u i)
    (hd : ∀ u i, ∃ k : ℕ, k ≠ 0 ∧
      ∀ y : ℚ_[3], ((0 : ℝ), 3 ^ k * y) ∈ H u i → ((0 : ℝ),y) ∈ H u i) :
    0 < μ {u | ∀ i, H u i = ⊤} := by
  let A : Γ → Set (U × (Fin s → Bits)) := fun d =>
    {p | rep p * (g * d.val)⁻¹ ∈ L}
  have hm : ∀ d, MeasurableSet (A d) :=
    fun d => (hl.preimage (hr.mul (continuous_const (y := (g * d.val)⁻¹)))).measurableSet
  refine force_planes_of_cover hinv h A hm hb ?_ H hc ?_ hd
  · rintro p ⟨l,hl'⟩
    let d : Γ := ⟨(l.val * g)⁻¹ * rep p, QuotientGroup.eq.mp hl'.symm⟩
    have e : rep p = l.val * (g * d.val) := by
      rw [← mul_assoc]
      exact (mul_inv_cancel_left _ _).symm
    refine mem_iUnion.mpr ⟨d, ?_⟩
    change rep p * (g * d.val)⁻¹ ∈ L
    rw [e, mul_inv_cancel_right]
    exact l.property
  · intro d u i e f he hf hij
    apply hdiff u i e f _ hij
    have hx := L.mul_mem he (L.inv_mem hf)
    change rep (u,e) * (g * d.val)⁻¹ * (rep (u,f) * (g * d.val)⁻¹)⁻¹ ∈ L at hx
    rwa [mul_inv_rev (rep (u,f)), inv_inv, ← mul_assoc, inv_mul_cancel_right] at hx

end Orbit

/-- Countability of the diagonal coefficient ring. -/
theorem countable_integers : Countable integers := by
  apply countable_coe_iff.mpr
  apply (Set.countable_range (fun p : ℤ × ℕ => frac3 p.1 p.2)).mono
  intro x hx
  obtain ⟨a,n,rfl⟩ := mem_integers.mp hx
  exact ⟨(a,n), rfl⟩

/-- Countability of the whole embedded arithmetic subgroup. -/
theorem countable_lattice (ι : Type) [Fintype ι] [DecidableEq ι] :
    Countable (lattice ι) := by
  haveI := countable_integers
  let f : lattice ι → (ι → ι → integers) := fun g i j =>
    ⟨g.val i j, mem_lattice.mp g.property i j⟩
  apply Function.Injective.countable (f := f)
  intro x y he
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact congrArg (fun z : ι → ι → integers => (z i j).val) he

end BinaryShift
