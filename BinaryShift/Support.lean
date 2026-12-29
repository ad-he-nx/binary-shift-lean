module

public import BinaryShift.Planes
public import BinaryShift.Twists
public import BinaryShift.FiniteProjection

@[expose] public section


/-!
The supporting subgroup contains the entire product of the real unipotent
group and the finite special linear group (§2.3). The lifting step below
uses the kernel of the real projection, so there is no assumption that
the two local coordinates of a member of the subgroup can be separated.
-/

open MeasureTheory Set

noncomputable section
namespace BinaryShift
open Cycle

variable {s : ℕ} [NeZero s]

theorem real_edge (u : rotations) (i : Fin s) (z : Places) :
    realMap (edge u i z) = unipotent (Pi.single i z.1) := by
  rw [edge, map_mul, map_mul, map_inv, real_twist, one_mul, inv_one, mul_one, real_unipotent]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem finite_edge (u : rotations) (i : Fin s) (z : Places) :
    finiteMap (edge u i z) =
      twist (finiteUnit u) * unipotent (Pi.single i z.2) * (twist (finiteUnit u))⁻¹ := by
  have he : (fun j => ((Pi.single i z : Fin s → Places) j).2) = Pi.single i z.2 := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  rw [edge, map_mul, map_mul, map_inv, finite_twist, finite_unipotent, he]

theorem finiteLift_edge (u : rotations) (i : Fin s) (t : ℚ_[3]) :
    finiteLift (twist (finiteUnit u) * unipotent (Pi.single i t) * (twist (finiteUnit u))⁻¹) =
      edge u i (0,t) := by
  apply two_place_ext
  · rw [realMap_finiteLift, real_edge]
    simp
  · rw [finiteMap_finiteLift, finite_edge]

/-- Infinite twisting on every edge yields all pure finite elements. -/
theorem finiteLift_mem_of_twists (hs : 2 ≤ s) (L : Subgroup (Ambient (Idx s)))
    (ht : Set.Infinite {u : rotations | ∀ i : Fin s, ∀ t : Places, edge u i t ∈ L})
    (g : LocalSL s) : finiteLift g ∈ L := by
  have he : L.comap finiteLift = ⊤ := by
    apply eq_top_of_twists _ hs
    intro i
    apply (ht.image finiteUnit_injective.injOn).mono
    rintro _ ⟨u, hu, rfl⟩ t
    rw [Subgroup.mem_comap, finiteLift_edge]
    exact hu i (0,t)
  exact (L.comap finiteLift).eq_top_iff'.mp he g

/-- All real unipotents occur in the image of the subgroup. -/
theorem real_unipotent_mem_of_twist (L : Subgroup (Ambient (Idx s))) (u : rotations)
    (hu : ∀ i : Fin s, ∀ t : Places, edge u i t ∈ L) (x : Fin s → ℝ) :
    unipotent x ∈ L.map realMap := by
  have hsum (A : Finset (Fin s)) :
      unipotent (∑ i ∈ A, (Pi.single i (x i) : Fin s → ℝ)) ∈ L.map realMap := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      rw [Finset.sum_insert hi, unipotent_add]
      exact (L.map realMap).mul_mem ⟨_, hu i (x i,0), real_edge u i (x i,0)⟩ ih
  have e : (∑ i, (Pi.single i (x i) : Fin s → ℝ)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [e] using hsum Finset.univ

/-- The product group forced by infinitely many twists. -/
theorem support_group_of_twists (hs : 2 ≤ s) (L : Subgroup (Ambient (Idx s)))
    (ht : Set.Infinite {u : rotations | ∀ i : Fin s, ∀ t : Places, edge u i t ∈ L}) :
    ∀ g : Ambient (Idx s), (∃ x : Fin s → ℝ, realMap g = unipotent x) → g ∈ L := by
  rintro g ⟨x, hx⟩
  obtain ⟨u,hu⟩ := ht.nonempty
  obtain ⟨a, ha, he⟩ := real_unipotent_mem_of_twist L u hu x
  have hk : a⁻¹ * g ∈ finiteLift.range := by
    rw [finiteLift_range, MonoidHom.mem_ker, map_mul, map_inv, he, hx, inv_mul_cancel]
  obtain ⟨b,hb⟩ := hk
  have hmem := L.mul_mem ha (finiteLift_mem_of_twists hs L ht b)
  rwa [hb, mul_inv_cancel_left] at hmem

/-- **Supporting subgroup conclusion of §2.3.** A positive orbit forces
the full real-unipotent times finite-special-linear subgroup. -/
theorem support_group [MeasurableSpace rotations] [OpensMeasurableSpace rotations]
    {μ : Measure rotations} [NullSingletonClass μ]
    {η : Fin s → Measure Bits} [∀ i, IsProbabilityMeasure (η i)]
    (hs : 2 ≤ s)
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (h : ∀ i, AtomlessFuture (η i))
    (L : Subgroup (Ambient (Idx s))) (hl : IsClosed (L : Set (Ambient (Idx s))))
    (g : Ambient (Idx s))
    (hb : 0 < μ.prod (Measure.pi η) {p : Model s | ∃ l : L,
      phi p = QuotientGroup.mk (l.val * g)})
    (hd : ∀ i : Fin s, ∃ (w : Fin s → ℤ) (hw : ∑ j, w j = 0),
      w 1 = 0 ∧ w (i+1) < w i ∧ diagAct w hw ∈ L) :
    ∀ a : Ambient (Idx s), (∃ x : Fin s → ℝ, realMap a = unipotent x) → a ∈ L :=
  support_group_of_twists hs L (infinite_twists_of_orbit hinv h L hl g hb hd)

end BinaryShift
