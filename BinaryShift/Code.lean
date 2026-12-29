module

public import BinaryShift.Arithmetic
public import BinaryShift.Real
public import BinaryShift.Padic
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

@[expose] public section


/-! The two halves of the shift in the diagonal arithmetic quotient. -/

noncomputable section
namespace BinaryShift

def code (e : Bits) : Places := (future e, past e)

@[fun_prop] theorem continuous_code : Continuous code :=
  continuous_future.prodMk continuous_past

theorem small_integer {x : Places} (hx : x ∈ integers) (hr : |x.1| < 1)
    (hp : ‖x.2‖ ≤ 1) : x = 0 := by
  obtain ⟨a,n,rfl⟩ := mem_integers.mp hx
  have ha := lattice_gap a n hr hp
  simp [ha, frac3]

theorem integers_closed : IsClosed (integers : Set Places) := by
  let H := integers.toAddSubgroup
  haveI : DiscreteTopology H := by
    apply discreteTopology_of_isOpen_singleton_zero
    have e : ({0} : Set H) = {x : H | |x.val.1| < 1 ∧ ‖x.val.2‖ < 1} := by
      ext x
      constructor
      · rintro rfl
        simp
      · exact fun h => Subtype.ext (small_integer x.property h.1 h.2.le)
    rw [e]
    exact (isOpen_lt continuous_subtypeVal.fst.abs continuous_const).inter
      (isOpen_lt continuous_subtypeVal.snd.norm continuous_const)
  exact AddSubgroup.isClosed_of_discreteTopology (U := H)

theorem lattice_closed (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsClosed (lattice ι : Set (Ambient ι)) := by
  have he : (lattice ι : Set (Ambient ι)) =
      {g : Ambient ι | ∀ i j, g i j ∈ integers} := Set.ext fun _ => mem_lattice
  simp only [he, Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    integers_closed.preimage (continuous_entry i j)

instance spaceT2 (ι : Type) [Fintype ι] [DecidableEq ι] : T2Space (Space ι) :=
  coset_hausdorff _ (lattice_closed ι)

/-- Even equality of the codes modulo the S-integers recovers every bit. -/
theorem code_separates {e f : Bits} (h : code e - code f ∈ integers) : e = f := by
  have hr : |future e - future f| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [future_nonneg e, future_nonneg f, future_le e, future_le f]
  have hp : ‖past e - past f‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_neg]
    exact max_le (norm_past_le e) (norm_past_le f)
  have he := sub_eq_zero.mp (small_integer h hr hp)
  funext i
  rcases lt_or_ge i 0 with hi | hi
  · exact past_inj (congrArg Prod.snd he) i hi
  · simpa [Int.toNat_of_nonneg hi] using
      future_eq_iff.mp (congrArg Prod.fst he) i.toNat

theorem code_carry (e : Bits) :
    (three : Places) * code e = code (shift 1 e) + digit e 0 := by
  ext
  · simpa [code, three] using future_shift e
  · simpa [code, three] using past_shift e

/-- All signed iterates, including negative time. -/
theorem code_iterate (n : ℤ) (e : Bits) :
    (↑(three ^ n) : Places) * code e - code (shift n e) ∈ integers := by
  let good := fun n : ℤ => ∀ e : Bits,
      (↑(three ^ n) : Places) * code e - code (shift n e) ∈ integers
  have plus : good 1 := by
    intro x
    rw [zpow_one, code_carry, add_sub_cancel_left]
    exact natCast_mem integers _
  have minus : good (-1) := by
    intro x
    have h := integers.mul_mem (three_pow_mem (-1)) (plus (shift (-1) x))
    rw [mul_sub, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel,
        zpow_zero, Units.val_one, one_mul, shift_cancel] at h
    simpa only [neg_sub] using integers.neg_mem h
  have add {m k : ℤ} (hm : good m) (hk : good k) : good (m+k) := by
    intro x
    have h := integers.add_mem (integers.mul_mem (three_pow_mem m) (hk x))
      (hm (shift k x))
    rw [mul_sub, sub_add_sub_cancel, ← mul_assoc, ← Units.val_mul, ← zpow_add,
        ← shift_add] at h
    exact h
  suffices good n from this e
  induction n using Int.induction_on with
  | zero => intro x; simp [integers.zero_mem]
  | succ i ih => exact add ih plus
  | pred i ih => simpa only [sub_eq_add_neg] using add ih minus

end BinaryShift
