module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


/-! The diagonal S-integer ring and the right coset space. -/

noncomputable section
namespace BinaryShift

abbrev Places := ℝ × ℚ_[3]

def frac3 (a : ℤ) (n : ℕ) : Places :=
  ((a : ℝ) / 3 ^ n, (a : ℚ_[3]) / 3 ^ n)

/-- The diagonal copy of ℤ[1/3]. The same numerator and denominator
are used at both places. -/
def integers : Subring Places where
  carrier := {x | ∃ a n, x = frac3 a n}
  zero_mem' := ⟨0, 0, by simp [frac3]; rfl⟩
  one_mem' := ⟨1, 0, by simp [frac3]; rfl⟩
  neg_mem' := by
    rintro _ ⟨a,n,rfl⟩
    exact ⟨-a,n, by simp [frac3, neg_div]⟩
  add_mem' := by
    rintro _ _ ⟨a,n,rfl⟩ ⟨b,m,rfl⟩
    refine ⟨a * 3^m + b * 3^n, n+m, ?_⟩
    ext <;> simp only [frac3, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_mul,
       Int.cast_pow, Int.cast_ofNat, pow_add] <;> field_simp
  mul_mem' := by
    rintro _ _ ⟨a,n,rfl⟩ ⟨b,m,rfl⟩
    refine ⟨a*b,n+m,?_⟩
    simp [frac3, pow_add, div_mul_div_comm]

theorem mem_integers {x : Places} : x ∈ integers ↔ ∃ a n, x = frac3 a n := Iff.rfl

theorem eq_zero_of_mem_of_fst {x : Places} (hx : x ∈ integers) (h : x.1 = 0) : x = 0 := by
  obtain ⟨a, n, rfl⟩ := mem_integers.mp hx
  have ha : a = 0 := by simpa [frac3] using h
  simp [ha, frac3]

/-- Three is a unit in the product of the local fields. -/
def three : Placesˣ :=
  ⟨(3,3), (3⁻¹,3⁻¹), by ext <;> norm_num, by ext <;> norm_num⟩

theorem three_pow_mem (m : ℤ) : (↑(three ^ m) : Places) ∈ integers := by
  have h : (three : Places) ∈ integers := ⟨3, 0, by simp [frac3, three]⟩
  have hi : (↑(three⁻¹) : Places) ∈ integers := ⟨1, 1, by simp [frac3, three]⟩
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact integers.pow_mem h _
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact integers.pow_mem hi _

open Matrix

variable (ι : Type) [Fintype ι] [DecidableEq ι]

abbrev Ambient := SpecialLinearGroup ι Places

/-- Literally the image of the special linear group over the diagonal ring. -/
def lattice : Subgroup (Ambient ι) :=
  (SpecialLinearGroup.map integers.subtype).range

abbrev Space := Ambient ι ⧸ lattice ι

variable {ι}

theorem mem_lattice {g : Ambient ι} : g ∈ lattice ι ↔ ∀ i j, g i j ∈ integers := by
  constructor
  · rintro ⟨a,rfl⟩ i j
    exact (a i j).property
  · intro h
    let a : Matrix ι ι integers := Matrix.of fun i j => ⟨g i j, h i j⟩
    have d : a.det = 1 := by
      apply integers.subtype_injective
      rw [RingHom.map_det, map_one]
      exact g.property
    exact ⟨⟨a,d⟩,rfl⟩

theorem continuous_entry (i j : ι) : Continuous (fun g : Ambient ι => g i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)

theorem coset_eq {g h : Ambient ι} :
    (QuotientGroup.mk g : Space ι) = QuotientGroup.mk h ↔ g⁻¹ * h ∈ lattice ι :=
  QuotientGroup.eq

/-- The right coset space of any closed subgroup is Hausdorff. -/
theorem coset_hausdorff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (hc : IsClosed (H : Set G)) : T2Space (G ⧸ H) := by
  let q : G → G ⧸ H := QuotientGroup.mk
  have ho : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  rw [t2_iff_isClosed_diagonal, ← (ho.prodMap ho).isQuotientMap.isClosed_preimage]
  have he : Prod.map q q ⁻¹' Set.diagonal (G ⧸ H) =
      (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' (H : Set G) := by
    ext p
    exact QuotientGroup.eq
  rw [he]
  exact hc.preimage (continuous_fst.inv.mul continuous_snd)

end BinaryShift
