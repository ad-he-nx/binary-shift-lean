module

public import BinaryShift.Code
public import BinaryShift.Cycle
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section


/-! The compact subset of the special linear quotient in §2.2. -/
noncomputable section
namespace BinaryShift
open Matrix Cycle

def four : ℤ_[3]ˣ :=
  (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    (by decide : Nat.Coprime 3 4))).unit

def rotations : Subgroup ℤ_[3]ˣ := (Subgroup.zpowers four).topologicalClosure

instance rotationsCompact : CompactSpace rotations :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact

def rotor : rotations := ⟨four, (Subgroup.zpowers four).le_topologicalClosure
  (Subgroup.mem_zpowers four)⟩

/-- View the compact twist at the finite place only. -/
def unitAtThree : rotations →* Placesˣ where
  toFun u :=
    ⟨(1, ((u.val : ℤ_[3]) : ℚ_[3])), (1, ((u.val⁻¹).val : ℚ_[3])),
     Prod.ext (one_mul _) (congrArg (fun x : ℤ_[3] => (x : ℚ_[3])) u.val.val_inv),
     Prod.ext (one_mul _) (congrArg (fun x : ℤ_[3] => (x : ℚ_[3])) u.val.inv_val)⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext (Prod.ext (one_mul _).symm rfl)

theorem unitAtThree_injective : Function.Injective unitAtThree := by
  intro u v h
  exact Subtype.ext (Units.ext (Subtype.ext (congrArg (fun w : Placesˣ => w.val.2) h)))

@[fun_prop] theorem continuous_unitAtThree : Continuous unitAtThree := by
  rw [Units.continuous_iff]
  have hc : Continuous (fun u : rotations => (unitAtThree u).val) :=
    continuous_const.prodMk
      ((show Continuous (fun u : ℤ_[3] => (u : ℚ_[3])) from continuous_subtypeVal).comp (Units.continuous_val.comp continuous_subtypeVal))
  refine ⟨hc, ?_⟩
  simpa only [Function.comp_def, map_inv] using hc.comp continuous_inv

abbrev Model (s : ℕ) := rotations × (Fin s → Bits)

variable {s : ℕ} [NeZero s]

def codes (e : Fin s → Bits) : Fin s → Places := fun i => code (e i)

def representative (p : Model s) : Ambient (Idx s) :=
  twist (unitAtThree p.1) * unipotent (codes p.2)

def phi (p : Model s) : Space (Idx s) := QuotientGroup.mk (representative p)

@[fun_prop] theorem continuous_representative : Continuous (representative (s := s)) :=
  (continuous_twist.comp (continuous_unitAtThree.comp continuous_fst)).mul
    (continuous_unipotent.comp (continuous_pi fun i =>
      continuous_code.comp ((continuous_apply i).comp continuous_snd)))

@[fun_prop] theorem continuous_phi : Continuous (phi (s := s)) :=
  QuotientGroup.continuous_mk.comp continuous_representative

theorem unipotent_mem {x : Fin s → Places} (h : ∀ i, x i ∈ integers) :
    unipotent x ∈ lattice (Idx s) := by
  apply mem_lattice.mpr
  intro i j
  change U x i j ∈ integers
  rw [U_apply]
  apply integers.add_mem
  · split <;> first | exact integers.one_mem | exact integers.zero_mem
  · split_ifs <;> first | exact integers.zero_mem | exact integers.neg_mem (h _) | exact h _

def realMap : Ambient (Idx s) →* SpecialLinearGroup (Idx s) ℝ :=
  SpecialLinearGroup.map (RingHom.fst _ _)

omit [NeZero s] in
theorem realMap_apply (g : Ambient (Idx s)) (i j : Idx s) : realMap g i j = (g i j).1 := rfl

theorem real_unipotent (x : Fin s → Places) :
    realMap (unipotent x) = unipotent (fun i => (x i).1) := by
  apply SpecialLinearGroup.ext
  intro i j
  rw [realMap_apply]
  change (U x i j).1 = U _ i j
  rw [U_apply, U_apply]
  split_ifs <;> rfl

omit [NeZero s] in
theorem real_twist (u : rotations) :
    realMap (s := s) (twist (unitAtThree u)) = 1 := by
  apply SpecialLinearGroup.ext
  intro i j
  rw [realMap_apply, twist_apply]
  change _ = (1 : Matrix _ _ ℝ) i j
  rw [Matrix.one_apply]
  split_ifs <;> simp [unitAtThree]

theorem real_representative (p : Model s) :
    realMap (representative p) = unipotent (fun i => future (p.2 i)) := by
  rw [representative, map_mul, real_twist, one_mul, real_unipotent]
  rfl

/-- Rationality at one place determines the entries at the other. -/
theorem lift_unipotent {g : Ambient (Idx s)} (hg : g ∈ lattice (Idx s))
    {x : Fin s → ℝ} (h : realMap g = unipotent x) :
    ∃ z : Fin s → Places, g = unipotent z := by
  let z := fun i : Fin s => g (i,true) (i+1,false)
  have hz : ∀ i, z i ∈ integers := fun _ => mem_lattice.mp hg _ _
  have hx : (fun i => (z i).1) = x := by
    funext i
    change realMap g (i,true) (i+1,false) = _
    rw [h]
    exact U_entry x i
  have hr : realMap g = realMap (unipotent z) := by rw [real_unipotent, hx, h]
  refine ⟨z, SpecialLinearGroup.ext _ _ fun i j => sub_eq_zero.mp ?_⟩
  apply eq_zero_of_mem_of_fst (integers.sub_mem (mem_lattice.mp hg i j)
    (mem_lattice.mp (unipotent_mem hz) i j))
  exact sub_eq_zero.mpr (congrArg (fun y : SpecialLinearGroup (Idx s) ℝ => y i j) hr)

theorem twist_eq_unipotent {u : Placesˣ} {z : Fin s → Places}
    (h : twist u = unipotent z) : u = 1 := by
  have hz : z = 0 := by
    funext i
    rw [← U_entry z i]
    change unipotent z (i,true) (i+1,false) = _
    rw [← h]
    simp [twist_apply]
  apply twist_injective (s := s)
  rw [h, hz, unipotent_zero, twist_one]

/-- Injectivity in the quotient, including the compact twist. -/
theorem phi_injective : Function.Injective (phi (s := s)) := by
  intro p q he
  have hg := coset_eq.mp he
  obtain ⟨z,hz⟩ := lift_unipotent hg (by
    rw [map_mul, map_inv, real_representative, real_representative, unipotent_inv,
      ← unipotent_add])
  unfold representative at hz hg
  have ht : p.1 = q.1 := by
    apply unitAtThree_injective
    apply inv_mul_eq_one.mp
    apply twist_eq_unipotent (z := codes p.2 + z + -codes q.2)
    rw [twist_mul, ← twist_inv, unipotent_add, unipotent_add, ← unipotent_inv, ← hz,
      _root_.mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel_left,
      mul_inv_cancel_right]
  rw [ht, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, unipotent_inv,
    ← unipotent_add, add_comm, ← sub_eq_add_neg] at hg
  refine Prod.ext ht (funext fun i => (code_separates ?_).symm)
  have h := mem_lattice.mp hg (i,true) (i+1,false)
  change U _ _ _ ∈ integers at h
  rwa [U_entry] at h

theorem phi_embedding : Topology.IsClosedEmbedding (phi (s := s)) :=
  continuous_phi.isClosedEmbedding phi_injective

def carrierSet (s : ℕ) [NeZero s] : Set (Space (Idx s)) := Set.range phi

theorem compact_carrier : IsCompact (carrierSet s) := isCompact_range continuous_phi

end BinaryShift
