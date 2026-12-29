module

public import BinaryShift.AmbientLaw

@[expose] public section


/-!
# The conventions of Section 1 on the ambient quotient

In (1) the source is the orbit of the given point. Its stabilizer need
not equal the lattice. The orbit has its homogeneous-space topology when
identified with L / Lₓ. No normality of either stabilizer is assumed.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set Topology
universe u

variable {r : ℕ} {η : Measure Bits} {μ : Measure (K r)}

namespace Paper

variable {L : Subgroup (G r)} {x : X r} {P : Type u} [Group P]
  {φ : L →* P} {B : Subgroup P}

/-- The induced map of homogeneous spaces in (1). -/
def quotientFactor (hB : (MulAction.stabilizer L x).map φ ≤ B) :
    L ⧸ MulAction.stabilizer L x → P ⧸ B := by
  refine Quotient.lift (fun l : L => (QuotientGroup.mk (φ l) : P ⧸ B)) ?_
  intro a b hab
  apply QuotientGroup.eq.mpr
  rw [← map_inv, ← map_mul]
  exact hB ⟨_, QuotientGroup.leftRel_apply.mp hab, rfl⟩

/-- Continuity uses the quotient topology on the homogeneous space. -/
theorem continuous_quotientFactor [TopologicalSpace P] (hc : Continuous φ)
    (hB : (MulAction.stabilizer L x).map φ ≤ B) :
    Continuous (quotientFactor hB) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (QuotientGroup.continuous_mk.comp hc)

/-- The map defined on points of the orbit itself. -/
def orbitFactor (hB : (MulAction.stabilizer L x).map φ ≤ B) :
    MulAction.orbit L x → P ⧸ B :=
  quotientFactor hB ∘ MulAction.orbitEquivQuotientStabilizer L x

theorem orbitFactor_apply (hB : (MulAction.stabilizer L x).map φ ≤ B) (l : L) :
    orbitFactor hB ⟨l • x, MulAction.mem_orbit x l⟩ = QuotientGroup.mk (φ l) := by
  have he : (⟨l • x, MulAction.mem_orbit x l⟩ : MulAction.orbit L x) =
      (MulAction.orbitEquivQuotientStabilizer L x).symm (QuotientGroup.mk l) :=
    Subtype.ext (MulAction.orbitEquivQuotientStabilizer_symm_apply L x l).symm
  rw [he, orbitFactor, Function.comp_apply, Equiv.apply_symm_apply]
  rfl

theorem orbitFactor_equivariant (hB : (MulAction.stabilizer L x).map φ ≤ B)
    (a : L) (y : MulAction.orbit L x) :
    orbitFactor hB (a • y) = φ a • orbitFactor hB y := by
  obtain ⟨y,hy⟩ := y
  obtain ⟨l,rfl⟩ := MulAction.mem_orbit_iff.mp hy
  have he : a • (⟨l • x,hy⟩ : MulAction.orbit L x) =
      ⟨(a*l) • x, MulAction.mem_orbit x (a*l)⟩ := Subtype.ext (mul_smul a l x).symm
  rw [he, orbitFactor_apply, orbitFactor_apply hB l, map_mul]
  rfl

/-- The stabilizer condition is necessary as well as sufficient. -/
theorem orbitFactor_iff :
    (MulAction.stabilizer L x).map φ ≤ B ↔
      ∃! F : MulAction.orbit L x → P ⧸ B,
        ∀ l : L, F ⟨l • x, MulAction.mem_orbit x l⟩ = QuotientGroup.mk (φ l) := by
  constructor
  · intro hB
    refine ⟨orbitFactor hB, orbitFactor_apply hB, ?_⟩
    intro F hF
    funext y
    obtain ⟨y,hy⟩ := y
    obtain ⟨l,rfl⟩ := MulAction.mem_orbit_iff.mp hy
    exact (hF l).trans (orbitFactor_apply hB l).symm
  · rintro ⟨F,hF,_⟩ _ ⟨l,hl,rfl⟩
    have he : (⟨(1 : L) • x, MulAction.mem_orbit x 1⟩ : MulAction.orbit L x) =
        ⟨l • x, MulAction.mem_orbit x l⟩ :=
      Subtype.ext ((one_smul _ _).trans (MulAction.mem_stabilizer_iff.mp hl).symm)
    have h := QuotientGroup.eq.mp ((hF 1).symm.trans ((congrArg F he).trans (hF l)))
    simpa using h

theorem orbit_mk (L : Subgroup (G r)) (g : G r) :
    MulAction.orbit L (QuotientGroup.mk g : X r) = orbit L g := by
  ext y
  rw [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨l,h⟩ => ⟨l,h.symm⟩, fun ⟨l,h⟩ => ⟨l,h.symm⟩⟩

theorem mem_stabilizer_mk (g : G r) (l : L) :
    l ∈ MulAction.stabilizer L (QuotientGroup.mk g : X r) ↔
      g⁻¹ * l.val * g ∈ lattice (Cycle.Idx (r+3)) := by
  rw [MulAction.mem_stabilizer_iff, eq_comm]
  change (QuotientGroup.mk g : X r) = QuotientGroup.mk (l.val * g) ↔ _
  rw [coset_eq, mul_assoc]

/-- Pull a finite-index subgroup of the actual matrix group back to parameters. -/
theorem finiteIndex_parameters (A₀ : Subgroup (G r))
    [h : (A₀.subgroupOf (acting r).range).FiniteIndex] : (A₀.comap (acting r)).FiniteIndex :=
  ⟨by rw [Subgroup.index_comap]; exact h.index_ne_zero⟩

/-- The lower-rank test on the matrix subgroup is the test on the parameter image. -/
theorem restricted_image (A₀ : Subgroup (G r)) (hA : A₀ ≤ (acting r).range) (hL : A₀ ≤ L)
    (φ : L →* P) :
    (φ.comp (restricted (A₀.comap (acting r)) L (fun _ ha => hL ha))).range =
      (A₀.subgroupOf L).map φ := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact ⟨_, a.property, rfl⟩
  · rintro _ ⟨l,hl,rfl⟩
    obtain ⟨a,ha⟩ := hA (Subgroup.mem_subgroupOf.mp hl)
    have hm : a ∈ A₀.comap (acting r) := by
      change acting r a ∈ A₀
      rw [ha]
      exact hl
    exact ⟨⟨a,hm⟩, congrArg φ (Subtype.ext ha)⟩


/-- A free-abelian map into a commutative image lifts by choosing individual
preimages of basis elements. The target group itself may be noncommutative. -/
private theorem lift_rank {n : ℕ} {D : Type} [CommGroup D] {Q : Type*} [Group Q]
    (f : D →* Q) (j : RankLattice n →* Q) (h : j.range ≤ f.range) :
    ∃ k : RankLattice n →* D, f.comp k = j := by
  let e (i : Fin n) : RankLattice n := Multiplicative.ofAdd (Pi.single i (1 : ℤ))
  choose b hb using fun i => show ∃ b, f b = j (e i) from h ⟨e i, rfl⟩
  let k : RankLattice n →* D :=
    { toFun := fun x => ∏ i, b i ^ x.toAdd i
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add, Finset.prod_mul_distrib] }
  refine ⟨k, MonoidHom.ext fun x => ?_⟩
  have he : (∏ i, (e i) ^ x.toAdd i) = x := by
    apply Multiplicative.toAdd.injective
    funext a
    simp [e, toAdd_prod, toAdd_zpow, Finset.sum_apply, Pi.single_apply]
  have hs (s : Finset (Fin n)) :
      f (∏ i ∈ s, b i ^ x.toAdd i) = j (∏ i ∈ s, e i ^ x.toAdd i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, map_mul, ih, map_zpow,
        map_zpow, hb]
  exact (hs Finset.univ).trans (congrArg j he)

/-- Passing to the Hausdorff quotient cannot create a discrete copy of the
tested rank in this abelian image. -/
private theorem noDiscreteCopy_comp {D : Type} [CommGroup D] {n : ℕ}
    [TopologicalSpace P] [IsTopologicalGroup P]
    {Q : Type*} [Group Q] [TopologicalSpace Q] (f : D →* P) (q : P →* Q) (hc : Continuous q)
    (h : NoDiscreteCopy n f.range) : NoDiscreteCopy n (q.comp f).range := by
  rintro ⟨j,hj,hdis,hsub⟩
  obtain ⟨k,hk⟩ := lift_rank _ _ hsub
  let i := f.comp k
  have hi (x) : q (i x) = j x := DFunLike.congr_fun hk x
  have hinj : Function.Injective i := fun x y hxy =>
    hj ((hi x).symm.trans ((congrArg q hxy).trans (hi y)))
  refine h ⟨i,hinj,?_,?_⟩
  · have hm (x : i.range) : q x.val ∈ j.range := by
      obtain ⟨_,z,rfl⟩ := x
      exact ⟨z,(hi z).symm⟩
    let a : i.range → j.range := fun x => ⟨q x.val,hm x⟩
    have ha : Continuous a := (hc.comp continuous_subtypeVal).subtype_mk _
    have he : a ⁻¹' {1} = {1} := by
      ext x
      constructor
      · obtain ⟨_,z,rfl⟩ := x
        intro hz
        have h1 : j z = 1 := (hi z).symm.trans (congrArg Subtype.val
          (show a ⟨i z, z, rfl⟩ = 1 from hz))
        have hz1 := hj (h1.trans (map_one j).symm)
        exact Subtype.ext (show i z = 1 by rw [hz1, map_one])
      · rintro (rfl : x = 1)
        exact Subtype.ext (map_one q)
    apply discreteTopology_of_isOpen_singleton_one
    rw [← he]
    exact (isOpen_discrete _).preimage ha
  · rintro _ ⟨x,rfl⟩
    exact ⟨k x,rfl⟩

variable [TopologicalSpace P] [IsTopologicalGroup P]
  [SecondCountableTopology P]

/-- Theorem 2(ii) with a point of the quotient, an actual finite-index matrix
subgroup, the orbit stabilizer, and the factor as a function on the orbit. -/
theorem factor [LocallyCompactSpace P] (h : Obstruction.{u} μ)
    (A₀ : Subgroup (G r)) (hA : A₀ ≤ (acting r).range)
    [hfin : (A₀.subgroupOf (acting r).range).FiniteIndex]
    (hL : A₀ ≤ L) (hc : IsClosed (L : Set (G r)))
    (hp : 0 < ambientLaw μ (MulAction.orbit L x))
    (hf : Continuous φ) (hlow : NoDiscreteCopy (r+2) ((A₀.subgroupOf L).map φ))
    (hb : IsClosed (B : Set P)) (hB : (MulAction.stabilizer L x).map φ ≤ B) :
    carrierSet (r+3) ⊆ MulAction.orbit L x ∧
      ∃ c : P ⧸ B, ∀ y : MulAction.orbit L x,
        y.val ∈ carrierSet (r+3) → orbitFactor hB y = c := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  rw [orbit_mk, ambientLaw_apply] at hp
  haveI := finiteIndex_parameters A₀
  obtain ⟨hs,hi⟩ := h.orbit_and_factor (A₀.comap (acting r)) L hc (fun _ ha => hL ha) g hp
  rw [← restricted_image A₀ hA hL] at hlow

  -- This also covers the convention where local compactness need not imply
  -- Hausdorffness. A closed subgroup is saturated under separation.
  haveI : SecondCountableTopology (SeparationQuotient P) :=
    SeparationQuotient.isQuotientMap_mk.secondCountableTopology SeparationQuotient.isOpenMap_mk
  let q : P →* SeparationQuotient P := SeparationQuotient.mkMonoidHom
  have hq : Continuous q := SeparationQuotient.continuous_mk
  have hlow' := noDiscreteCopy_comp _ q hq hlow
  have hb' : IsClosed (B.map q : Set (SeparationQuotient P)) :=
    SeparationQuotient.isClosedMap_mk _ hb
  obtain ⟨c,hc'⟩ := hi (SeparationQuotient P) (q.comp φ) (hq.comp hf) hlow' (B.map q)
    hb' fun l hl => ⟨φ l, hB ⟨l, (mem_stabilizer_mk g l).mpr hl, rfl⟩, rfl⟩
  obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨p,hp'⟩ := SeparationQuotient.surjective_mk z
  change q p = z at hp'
  subst z
  refine ⟨by rw [orbit_mk]; exact hs, QuotientGroup.mk p, ?_⟩
  rintro ⟨y,hy⟩ hm
  obtain ⟨l,rfl⟩ := MulAction.mem_orbit_iff.mp hy
  refine (orbitFactor_apply hB l).trans (QuotientGroup.eq.mpr ?_)
  have he : q (φ l)⁻¹ * q p ∈ B.map q := QuotientGroup.eq.mp (hc' l hm)
  rw [← map_inv, ← map_mul, map_inv φ] at he
  change (φ l)⁻¹ * p ∈ (B : Set P)
  rw [← SeparationQuotient.preimage_image_mk_closed hb]
  exact he

/-- The factor on every such orbit for the realized measure. -/
theorem realized_factor [LocallyCompactSpace P] (h : Realizes.{u} η μ)
    (A₀ : Subgroup (G r)) (hA : A₀ ≤ (acting r).range)
    [(A₀.subgroupOf (acting r).range).FiniteIndex]
    (hL : A₀ ≤ L) (hc : IsClosed (L : Set (G r)))
    (hp : 0 < ambientLaw μ (MulAction.orbit L x))
    (hf : Continuous φ) (hlow : NoDiscreteCopy (r+2) ((A₀.subgroupOf L).map φ))
    (hb : IsClosed (B : Set P)) (hB : (MulAction.stabilizer L x).map φ ≤ B) :
    carrierSet (r+3) ⊆ MulAction.orbit L x ∧
      ∃ c : P ⧸ B, ∀ y : MulAction.orbit L x,
        y.val ∈ carrierSet (r+3) → orbitFactor hB y = c :=
  factor h.obstruction A₀ hA hL hc hp hf hlow hb hB

/-- After restriction, the tested group can be *any* finite-index subgroup
of the original acting group. This includes further restrictions. -/
theorem component_factor [LocallyCompactSpace P] (h : Realizes.{u} η μ)
    {A : Subgroup (Parameters r)} [A.FiniteIndex] {S : Set (K r)}
    (hat : InvariantAtom μ A S)
    (A₀ : Subgroup (G r)) (hA : A₀ ≤ (acting r).range)
    [(A₀.subgroupOf (acting r).range).FiniteIndex]
    (hL : A₀ ≤ L) (hc : IsClosed (L : Set (G r)))
    (hp : 0 < ambientLaw (component μ S) (MulAction.orbit L x))
    (hf : Continuous φ) (hlow : NoDiscreteCopy (r+2) ((A₀.subgroupOf L).map φ))
    (hb : IsClosed (B : Set P)) (hB : (MulAction.stabilizer L x).map φ ≤ B) :
    carrierSet (r+3) ⊆ MulAction.orbit L x ∧
      ∃ c : P ⧸ B, ∀ y : MulAction.orbit L x,
        y.val ∈ carrierSet (r+3) → orbitFactor hB y = c :=
  factor ((h.components A inferInstance).2 S hat).2.2.2 A₀ hA hL hc hp hf hlow hb hB

end Paper
end BinaryShift
