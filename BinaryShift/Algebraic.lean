module

public import BinaryShift.PolynomialGroup
public import BinaryShift.FiniteProjection
public import BinaryShift.Planes

@[expose] public section


/-!
# Nullity of proper algebraic translates (§2.4)

The argument takes place at the finite projection only. This yields a stronger
conclusion: the real projection of representatives is completely unrestricted.
No invariance under the diagonal action is used.
-/

noncomputable section
namespace BinaryShift

open Cycle MeasureTheory Set

variable {s : ℕ} [NeZero s]

/-- Points with a representative whose finite part lies in a double translate.
All choices of real representative are allowed. -/
def finiteTranslate (H : Subgroup (LocalSL s)) (g h : Ambient (Idx s)) :
    Set (Space (Idx s)) :=
  {x | ∃ y : Ambient (Idx s), finiteMap y ∈ H ∧ x = QuotientGroup.mk (g * y * h)}

private theorem finite_edge_difference (u : rotations) (i : Fin s) (e f : Fin s → Bits)
    (hj : ∀ j, j ≠ i → e j = f j) :
    finiteMap (representative (u,e)) * (finiteMap (representative (u,f)))⁻¹ =
    twist (finiteUnit u) * unipotent (Pi.single i (past (e i) - past (f i))) *
      (twist (finiteUnit u))⁻¹ := by
  rw [← map_inv, ← map_mul, representative_difference u i e f hj, edge, map_mul, map_mul,
      map_inv, finite_twist, finite_unipotent]
  have h : (fun j => ((Pi.single i (code (e i) - code (f i)) : Fin s → Places) j).2) =
      Pi.single i (past (e i) - past (f i)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [code]
    · simp [h]
  rw [h]

private theorem left_difference {G : Type*} [Group G] {H : Subgroup G} (g h a b : G)
    (ha : g⁻¹ * a * h⁻¹ ∈ H) (hb : g⁻¹ * b * h⁻¹ ∈ H) :
    g⁻¹ * (a * b⁻¹) * g ∈ H := by
  have hh := H.mul_mem ha (H.inv_mem hb)
  rwa [mul_inv_rev (g⁻¹ * b), inv_inv, ← mul_assoc, inv_mul_cancel_right,
    mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc g⁻¹] at hh

variable {η : Fin s → Measure Bits} [∀ i, IsProbabilityMeasure (η i)]

/-- A positive section at a fixed twist forces the entire conjugated line.
Polynomiality replaces the inverse-dilation hypothesis used for closed orbits. -/
theorem algebraic_line_of_section
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (ha : ∀ i, AtomlessFuture (η i))
    {H : Subgroup (LocalSL s)} (hAlg : IsPolynomialGroup H)
    (g h : LocalSL s) (u : rotations)
    (hb : 0 < Measure.pi η {e | g⁻¹ * finiteMap (representative (u,e)) * h⁻¹ ∈ H})
    (i : Fin s) :
    ∀ t : ℚ_[3], g⁻¹ * (twist (finiteUnit u) * unipotent (Pi.single i t) *
      (twist (finiteUnit u))⁻¹) * g ∈ H := by
  let A := {e | g⁻¹ * finiteMap (representative (u,e)) * h⁻¹ ∈ H}
  have hm : MeasurableSet A := (hAlg.closed.preimage (show Continuous
      (fun e => g⁻¹ * finiteMap (representative (u,e)) * h⁻¹) by fun_prop)).measurableSet
  obtain ⟨f, hf, he, hj⟩ := positive_coordinate_section η i hm hb
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hf.ne'
  have hinf : Set.Infinite ((fun z => z - past x) '' (past '' (f ⁻¹' A))) :=
    (show Set.Infinite (past '' (f ⁻¹' A)) from
      fun h => (uncountable_coordinates (hinv i) (ha i) hf).2 h.countable).image
        (fun _ _ _ _ h => sub_left_inj.mp h)
  let a := g⁻¹ * twist (finiteUnit u)
  have heq (t : ℚ_[3]) : a * unipotent (Pi.single i t) * a⁻¹ =
      g⁻¹ * (twist (finiteUnit u) * unipotent (Pi.single i t) *
      (twist (finiteUnit u))⁻¹) * g := by
    simp only [a, mul_inv_rev, inv_inv, mul_assoc]
  intro t
  rw [← heq]
  refine hAlg.edge i a (hinf.mono ?_) t
  rintro _ ⟨_, ⟨e, he', rfl⟩, rfl⟩
  have hd := left_difference (H := H) g h (finiteMap (representative (u, f e)))
    (finiteMap (representative (u, f x))) he' hx
  rw [finite_edge_difference u i _ _ (hj e x), he, he] at hd
  rw [← heq] at hd
  exact hd

variable [MeasurableSpace rotations] [OpensMeasurableSpace rotations]
    {μ : Measure rotations} [NullSingletonClass μ]

/-- Every proper polynomial subgroup at the finite place gives measure-zero
translates in the quotient. This statement measures the preimage. -/
theorem finiteTranslate_preimage_null (hs : 2 ≤ s)
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (ha : ∀ i, AtomlessFuture (η i))
    {H : Subgroup (LocalSL s)} (hAlg : IsPolynomialGroup H) (hproper : H ≠ ⊤)
    (g h : Ambient (Idx s)) :
    μ.prod (Measure.pi η) (phi ⁻¹' finiteTranslate H g h) = 0 := by
  by_contra hn
  haveI := countable_lattice (Idx s)
  let a := finiteMap g
  let b := fun d : lattice (Idx s) => finiteMap (h * d.val)
  let A := fun d : lattice (Idx s) =>
    {p : Model s | a⁻¹ * finiteMap (representative p) * (b d)⁻¹ ∈ H}
  have hm (d) : MeasurableSet (A d) :=
    (hAlg.closed.preimage (show Continuous
      (fun p => a⁻¹ * finiteMap (representative p) * (b d)⁻¹) by fun_prop)).measurableSet
  have hcover : phi ⁻¹' finiteTranslate H g h ⊆ ⋃ d, A d := by
    rintro p ⟨y, hy, he⟩
    let d : lattice (Idx s) :=
      ⟨(g * y * h)⁻¹ * representative p, QuotientGroup.eq.mp he.symm⟩
    have hr : representative p = g * y * (h * d.val) := by
      rw [← mul_assoc]
      exact (mul_inv_cancel_left _ _).symm
    refine mem_iUnion.mpr ⟨d, ?_⟩
    change a⁻¹ * finiteMap (representative p) * (b d)⁻¹ ∈ H
    rw [hr, map_mul, map_mul]
    change a⁻¹ * (a * finiteMap y * b d) * (b d)⁻¹ ∈ H
    rwa [← mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right]
  let L := H.comap (MulAut.conj a⁻¹).toMonoidHom
  have hL : L = ⊤ := by
    refine eq_top_of_twists L hs fun i => ?_
    let S := {u : rotations | ∀ t : ℚ_[3],
      twist (finiteUnit u) * unipotent (Pi.single i t) * (twist (finiteUnit u))⁻¹ ∈ L}
    have hp : 0 < μ S := by
      refine positive_of_sections A hm (pos_iff_ne_zero.mpr hn) hcover ?_
      intro d u hu t
      change a⁻¹ * _ * (a⁻¹)⁻¹ ∈ H
      rw [inv_inv]
      exact algebraic_line_of_section hinv ha hAlg a (b d) u hu i t
    have hS : S.Infinite := fun hfin => hp.ne' (hfin.measure_zero μ)
    exact (hS.image finiteUnit_injective.injOn).mono (by rintro _ ⟨u,hu,rfl⟩; exact hu)
  apply hproper
  apply top_unique
  intro x _
  have hx : (MulAut.conj a⁻¹).symm x ∈ L := by rw [hL]; trivial
  change (MulAut.conj a⁻¹) ((MulAut.conj a⁻¹).symm x) ∈ H at hx
  rwa [MulEquiv.apply_symm_apply] at hx

omit [OpensMeasurableSpace rotations] in
/-- In particular, the pushforward measure of every such translate is zero,
including the possibilities of translation on both sides. -/
theorem finiteTranslate_null [BorelSpace rotations]
    [MeasurableSpace (Space (Idx s))] [BorelSpace (Space (Idx s))] (hs : 2 ≤ s)
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (ha : ∀ i, AtomlessFuture (η i))
    {H : Subgroup (LocalSL s)} (hAlg : IsPolynomialGroup H) (hproper : H ≠ ⊤)
    (g h : Ambient (Idx s)) :
    ((μ.prod (Measure.pi η)).map phi) (finiteTranslate H g h) = 0 := by
  rw [phi_embedding.measurableEmbedding.map_apply]
  exact finiteTranslate_preimage_null hs hinv ha hAlg hproper g h

end BinaryShift
