module

public import BinaryShift.Weights
public import BinaryShift.Laws
public import BinaryShift.RotorErgodic

@[expose] public section


/-!
Small return elements of the compact carrier. Two facts enter the proof.
Compactness gives one neighbourhood of the identity on which every return
lifts without an arithmetic carry. The countable chain condition for finite
measures then supplies arbitrarily small returns with nontrivial real part.
-/

open Filter MeasureTheory Set Topology

noncomputable section
namespace BinaryShift
open Cycle

variable {s : ℕ} [NeZero s]

instance ambientSecondCountable (s : ℕ) : SecondCountableTopology (Ambient (Idx s)) := by
  let f : Ambient (Idx s) → Idx s → Idx s → Places := fun g => g.val
  have hf : IsEmbedding f := ⟨⟨rfl⟩, fun _ _ h => Subtype.ext h⟩
  exact hf.secondCountableTopology

omit [NeZero s] in
/-- Removing the identity leaves a closed set of lattice elements. -/
theorem closed_nonidentity_lattice (s : ℕ) :
    IsClosed {g : Ambient (Idx s) | g ∈ lattice (Idx s) ∧ g ≠ 1} := by
  let V := {z : Places | |z.1| < 1 ∧ ‖z.2‖ < 1}
  have hv : IsOpen V := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  let W : Set (Ambient (Idx s)) :=
    ⋂ i, ⋂ j, (fun g : Ambient (Idx s) => g i j - (1 : Ambient (Idx s)) i j) ⁻¹' V
  have hw : IsOpen W := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    hv.preimage ((continuous_entry i j).sub continuous_const)
  have he : {g : Ambient (Idx s) | g ∈ lattice (Idx s) ∧ g ≠ 1} =
      (lattice (Idx s) : Set (Ambient (Idx s))) ∩ Wᶜ := by
    ext g
    constructor
    · rintro ⟨hg,hg'⟩
      refine ⟨hg, fun h => hg' ?_⟩
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      have hh := mem_iInter₂.mp h i j
      exact sub_eq_zero.mp (small_integer (integers.sub_mem (mem_lattice.mp hg i j)
        (mem_lattice.mp (lattice (Idx s)).one_mem i j)) hh.1 hh.2.le)
    · rintro ⟨hg,hg'⟩
      refine ⟨hg, ?_⟩
      rintro rfl
      apply hg'
      exact mem_iInter₂.mpr fun i j => by simp [V]
  rw [he]
  exact (lattice_closed _).inter hw.isClosed_compl

/-- On one uniform neighbourhood of the identity a return between two
points of the compact carrier lifts to equality of their representatives. -/
theorem eventually_lift_return (s : ℕ) [NeZero s] :
    ∀ᶠ g : Ambient (Idx s) in 𝓝 1, ∀ p q : Model s,
      g • phi p = phi q → g * representative p = representative q := by
  let D := {g : Ambient (Idx s) | g ∈ lattice (Idx s) ∧ g ≠ 1}
  let f : Ambient (Idx s) × (Model s × Model s) → Ambient (Idx s) :=
    fun z => (representative z.2.2)⁻¹ * (z.1 * representative z.2.1)
  have hf : Continuous f := (continuous_representative.comp continuous_snd.snd).inv.mul
    (continuous_fst.mul (continuous_representative.comp continuous_snd.fst))
  have hc : IsClosed (Prod.fst '' (f ⁻¹' D)) :=
    isClosedMap_fst_of_compactSpace _ ((closed_nonidentity_lattice s).preimage hf)
  have ho : (1 : Ambient (Idx s)) ∉ Prod.fst '' (f ⁻¹' D) := by
    rintro ⟨⟨a,p,q⟩, h, ha⟩
    change a = 1 at ha
    subst a
    change (representative q)⁻¹ * (1 * representative p) ∈ D at h
    rw [one_mul] at h
    have he : q = p := phi_injective (coset_eq.mpr h.1)
    subst q
    exact h.2 (inv_mul_cancel _)
  filter_upwards [hc.isOpen_compl.mem_nhds ho] with g hg
  intro p q he
  have h : (representative q)⁻¹ * (g * representative p) ∈ lattice (Idx s) :=
    coset_eq.mp he.symm
  by_contra hn
  exact hg ⟨(g,p,q), ⟨h, fun hh => hn (inv_mul_eq_one.mp hh).symm⟩, rfl⟩

theorem eventually_real_unipotent_return (s : ℕ) [NeZero s] :
    ∀ᶠ g : Ambient (Idx s) in 𝓝 1, ∀ x ∈ carrierSet s,
      g • x ∈ carrierSet s → ∃ t : Fin s → ℝ, realMap g = unipotent t := by
  filter_upwards [eventually_lift_return s] with g hg
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  have he := hg p q hq.symm
  have hm : g = representative q * (representative p)⁻¹ := by
    rw [← he, mul_inv_cancel_right]
  rw [hm, map_mul, map_inv, real_representative, real_representative,
    unipotent_inv, ← unipotent_add]
  exact ⟨_,rfl⟩

section SmallReturns

variable {G X R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [Group R] [MulAction G X] [MeasurableSpace X]

/-- Every neighbourhood of one contains a return with nontrivial projection.
If there were none, each small piece would yield pairwise disjoint sets of
positive measure indexed by its distinct projections. Second countability
then makes the whole image countable. -/
theorem small_projected_return (L : Subgroup G) (π : G →* R)
    (hu : ¬ (π '' (L : Set G)).Countable)
    (ν : Measure X) [IsFiniteMeasure ν] {K : Set X} (hm : MeasurableSet K) (hp : 0 < ν K)
    (hi : ∀ a ∈ L, MeasurePreserving (fun x : X => a • x) ν ν)
    (V : Set G) (hv : V ∈ 𝓝 1) :
    ∃ a ∈ V, a ∈ L ∧ π a ≠ 1 ∧ ∃ x ∈ K, a • x ∈ K := by
  have localU (g : G) : ∃ U ∈ 𝓝 g, ∀ b ∈ U, ∀ c ∈ U, b * c⁻¹ ∈ V := by
    have hc : Continuous (fun p : G × G => p.1 * p.2⁻¹) :=
      continuous_fst.mul continuous_snd.inv
    have hh : V ∈ 𝓝 (g * g⁻¹) := by rwa [mul_inv_cancel]
    obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp
      (hc.continuousAt.preimage_mem_nhds (x := (g,g)) hh)
    exact ⟨U ∩ W, inter_mem hU hW, fun b hb c hc' => hUW (a := (b,c)) ⟨hb.1, hc'.2⟩⟩
  choose U hU hdiv using localU
  obtain ⟨D,hD,hcover⟩ := TopologicalSpace.countable_cover_nhds hU
  by_contra hn
  have hcount (g : G) : (π '' ((L : Set G) ∩ U g)).Countable := by
    let B := π '' ((L : Set G) ∩ U g)
    have hex (b : B) : ∃ a : G, (a ∈ L ∧ a ∈ U g) ∧ π a = b.val := b.property
    choose a ha he using hex
    let A : B → Set X := fun b => (fun x => a b • x) ⁻¹' K
    have hmA : ∀ b, MeasurableSet (A b) := fun b => (hi _ (ha b).1).measurable hm
    have hpA (b : B) : 0 < ν (A b) := by
      unfold A
      rwa [(hi _ (ha b).1).measure_preimage hm.nullMeasurableSet]
    have hd : Pairwise (Function.onFun Disjoint A) := by
      intro b c hbc
      refine disjoint_left.mpr ?_
      intro x hx hy
      apply hn
      refine ⟨a b * (a c)⁻¹, hdiv g _ (ha b).2 _ (ha c).2,
        L.mul_mem (ha b).1 (L.inv_mem (ha c).1), ?_, a c • x, hy, ?_⟩
      · rw [map_mul, map_inv, he, he]
        exact fun h => hbc (Subtype.ext (mul_inv_eq_one.mp h))
      · rw [mul_smul, inv_smul_smul]
        exact hx
    have hcnt := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) hmA hd
    exact countable_coe_iff.mp (countable_univ_iff.mp (hcnt.mono (fun b _ => hpA b)))
  apply hu
  have htotal : (⋃ g ∈ D, π '' ((L : Set G) ∩ U g)).Countable :=
    hD.biUnion fun g _ => hcount g
  apply htotal.mono
  rintro _ ⟨a,ha,rfl⟩
  have hc : a ∈ ⋃ g ∈ D, U g := hcover.symm ▸ mem_univ _
  obtain ⟨g,hg,hag⟩ := mem_iUnion₂.mp hc
  exact mem_iUnion₂.mpr ⟨g,hg,a,⟨ha,hag⟩,rfl⟩

end SmallReturns

variable [MeasurableSpace (Space (Idx s))] [BorelSpace (Space (Idx s))]

/-- An invariant finite measure charging the carrier, with an uncountable real
projection of the acting subgroup, forces a sequence of nontrivial real
unipotent projections tending to the identity. -/
theorem near_unipotents (L : Subgroup (Ambient (Idx s)))
    (h : ¬ (realMap '' (L : Set (Ambient (Idx s)))).Countable)
    (ν : Measure (Space (Idx s))) [IsFiniteMeasure ν] (hp : 0 < ν (carrierSet s))
    (hi : ∀ a ∈ L, MeasurePreserving (fun x => a • x) ν ν) :
    ∃ a : ℕ → Ambient (Idx s), Tendsto a atTop (𝓝 1) ∧ ∀ n,
      a n ∈ L ∧ realMap (a n) ≠ 1 ∧ ∃ x : Fin s → ℝ, realMap (a n) = unipotent x := by
  let S := {g : Ambient (Idx s) | g ∈ L ∧ realMap g ≠ 1 ∧
    ∃ x : Fin s → ℝ, realMap g = unipotent x}
  have hc : (1 : Ambient (Idx s)) ∈ closure S := by
    refine mem_closure_iff_nhds.mpr ?_
    intro V hv
    obtain ⟨a, ⟨ha,hu⟩, hl, hr, x, hx, hrx⟩ := small_projected_return L realMap h ν
      compact_carrier.measurableSet hp hi _ (inter_mem hv (eventually_real_unipotent_return s))
    exact ⟨a, ha, hl, hr, hu x hx hrx⟩
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hc
  exact ⟨a,ht,ha⟩

end BinaryShift
