module

public import BinaryShift.Action
public import BinaryShift.Rank
public import Mathlib.GroupTheory.Index

@[expose] public section


/-! The integer weights and the closed, discrete acting group. The parameter
r below counts the directions after the first two, so the rank is r+2. -/
noncomputable section
namespace BinaryShift
open Cycle

variable {r : ℕ}

abbrev Parameters (r : ℕ) := RankLattice (r+2)
abbrev Blocks (r : ℕ) := Fin (r+3)

/-- The first r+2 rows of the weight map of §2.1 (indices start at zero). -/
def rows (x : Parameters r) (i : Fin (r+2)) : ℤ :=
  if i = 0 then x.toAdd 0 + x.toAdd 1
  else if i = 1 then x.toAdd 1
  else x.toAdd i + (i.val : ℤ) * (x.toAdd 0 + x.toAdd 1)

def weights (x : Parameters r) : Blocks r → ℤ :=
  Fin.snoc (α := fun _ => ℤ) (rows x) (-∑ i, rows x i)

theorem weight_cast (x : Parameters r) (i : Fin (r+2)) :
    weights x i.castSucc = rows x i := Fin.snoc_castSucc _ _ _

theorem weights_zero (x : Parameters r) : ∑ i, weights x i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [weights]

theorem weights_mul (x y : Parameters r) : weights (x*y) = weights x + weights y := by
  have he (i : Fin (r+2)) : rows (x*y) i = rows x i + rows y i := by
    simp only [rows, show (x*y).toAdd = x.toAdd + y.toAdd from rfl, Pi.add_apply]
    split_ifs <;> ring
  funext i
  cases i using Fin.lastCases with
  | last => simp [weights, he, Finset.sum_add_distrib, add_comm]
  | cast i => simp [weight_cast, he]

theorem weight_first (x : Parameters r) : weights x 0 = x.toAdd 0 + x.toAdd 1 := by
  simpa [rows] using weight_cast x 0

theorem weight_second (x : Parameters r) : weights x 1 = x.toAdd 1 := by
  have h : (1 : Fin (r+2)).castSucc = 1 := by ext; simp
  simpa [h, rows] using weight_cast x 1

theorem weight_gap (x : Parameters r) : weights x 0 - weights x 1 = x.toAdd 0 := by
  rw [weight_first, weight_second, add_sub_cancel_right]

theorem weights_injective : Function.Injective (weights (r := r)) := by
  intro x y he
  have h₀ : x.toAdd 0 = y.toAdd 0 := by rw [← weight_gap, he, weight_gap]
  have h₁ : x.toAdd 1 = y.toAdd 1 := by rw [← weight_second, he, weight_second]
  apply Multiplicative.toAdd.injective
  funext i
  by_cases a : i = 0
  · exact a.symm ▸ h₀
  by_cases b : i = 1
  · exact b.symm ▸ h₁
  have hr := congrFun he i.castSucc
  simpa [weight_cast, rows, a, b, h₀, h₁] using hr

@[simp] theorem weights_one : weights (1 : Parameters r) = 0 := by
  funext i
  cases i using Fin.lastCases <;> simp [weights, rows]

def acting (r : ℕ) : Parameters r →* Ambient (Idx (r+3)) where
  toFun x := diagAct (weights x) (weights_zero x)
  map_one' := by simp [diagAct_zero]
  map_mul' x y := by
    simp only [weights_mul]
    exact diagAct_add _ _ _ _ _

theorem weights_pow (x : Parameters r) (n : ℕ) (i : Blocks r) :
    weights (x^n) i = (n : ℤ) * weights x i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, weights_mul, Pi.add_apply, ih, Nat.cast_succ, add_mul, one_mul]

theorem real_diagonal (x : Parameters r) (i : Blocks r) :
    (acting r x (i,false) (i,false)).1 = (3 : ℝ) ^ weights x i := by
  change realMap (diagAct (weights x) _) (i,false) (i,false) = _
  rw [diagAct, map_mul, real_twist, mul_one, realMap_apply]
  change (D three (weights x) (i,false) (i,false)).1 = _
  rw [D, Matrix.diagonal_apply_eq]
  change (↑(three ^ weights x i) : Places).1 = _
  cases weights x i with
  | ofNat n => simp [three]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, ← inv_pow]; simp [three]

theorem acting_injective (r : ℕ) : Function.Injective (acting r) := by
  intro x y he
  apply weights_injective
  funext i
  apply (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective
  change (3 : ℝ) ^ weights x i = 3 ^ weights y i
  rw [← real_diagonal, ← real_diagonal, he]

theorem acting_diagonal (x : Parameters r) (i j : Idx (r+3)) (h : i ≠ j) :
    acting r x i j = 0 := by
  change (D three (weights x) * Matrix.diagonal (twistEntry (s:=r+3) (unitAtThree (rotor ^ (weights x 1))))) i j = _
  rw [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ h]

instance ambientT2 (ι : Type) [Fintype ι] [DecidableEq ι] : T2Space (Ambient ι) := by
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.t2Space

/-- At the real place a small neighborhood cuts out the identity. -/
theorem acting_discrete (r : ℕ) : DiscreteTopology (acting r).range := by
  let V := fun i : Blocks r => {g : Ambient (Idx (r+3)) | (g (i,false) (i,false)).1 < 2}
  have ho : IsOpen (⋂ i, V i) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (continuous_entry _ _).fst continuous_const
  have hm : (1 : Ambient (Idx (r+3))) ∈ ⋂ i, V i := by
    refine Set.mem_iInter.mpr fun i => ?_
    change ((1 : Matrix _ _ Places) (i,false) (i,false)).1 < 2
    norm_num
  apply (faithful_discrete_of_finite_preimage (acting r) (ho.mem_nhds hm) ?_).2
  refine (Set.finite_singleton (1 : Parameters r)).subset ?_
  intro x hg
  have hn (i : Blocks r) : weights x i ≤ 0 := by
    have h := Set.mem_iInter.mp hg i
    change (acting r x (i,false) (i,false)).1 < 2 at h
    rw [real_diagonal] at h
    by_contra! hpos
    have hle := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).monotone
      (show (1 : ℤ) ≤ weights x i by omega)
    norm_num at hle
    linarith
  have hz : weights x = 0 := by
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hn j)).mp
      (weights_zero x) _ (Finset.mem_univ i)
  exact weights_injective (hz.trans weights_one.symm)

theorem acting_closed (r : ℕ) : IsClosed ((acting r).range : Set (Ambient (Idx (r+3)))) := by
  haveI := acting_discrete r
  exact Subgroup.isClosed_of_discrete

/-- The basis in the draft parametrizes the entire zero-sum sublattice. -/
theorem weights_surjective (w : Blocks r → ℤ) (hw : ∑ i, w i = 0) :
    ∃ x : Parameters r, weights x = w := by
  let x : Parameters r := Multiplicative.ofAdd fun i =>
    if i = 0 then w 0 - w 1 else if i = 1 then w 1 else
      w i.castSucc - (i.val : ℤ) * w 0
  have h₀ : x.toAdd 0 = w 0 - w 1 := by simp [x]
  have h₁ : x.toAdd 1 = w 1 := by simp [x]
  have he (i : Fin (r+2)) : weights x i.castSucc = w i.castSucc := by
    rw [weight_cast, rows, h₀, h₁, sub_add_cancel]
    split
    · next a => simp [a]
    · next a =>
      split
      · next b => rw [b, show (1 : Fin (r+2)).castSucc = 1 by ext; simp]
      · next b => simp [x, a, b]
  refine ⟨x, funext fun i => ?_⟩
  cases i using Fin.lastCases with
  | cast i => exact he i
  | last =>
    have h := weights_zero x
    rw [Fin.sum_univ_castSucc] at hw h
    simp_rw [he] at h
    exact add_left_cancel (h.trans hw.symm)

theorem weight_separation (i j : Blocks r) (h : i ≠ j) :
    ∃ x : Parameters r, weights x 1 = 0 ∧ weights x j < weights x i := by
  have ex (k : Blocks r) : ∃ t : Blocks r, t ≠ k ∧ t ≠ 1 := by
    by_cases hk : k = 0
    · exact ⟨⟨2, by omega⟩, by simp [hk, Fin.ext_iff], by simp [Fin.ext_iff]⟩
    · exact ⟨0, Ne.symm hk, by simp⟩
  have pair (a b : Blocks r) : ∃ x : Parameters r,
      weights x = Pi.single a 1 - Pi.single b 1 := by
    apply weights_surjective
    simp [Finset.sum_sub_distrib, Pi.single_apply]
  by_cases hi : i = 1
  · subst i
    obtain ⟨k,hk,hk'⟩ := ex j
    obtain ⟨x,hx⟩ := pair k j
    exact ⟨x, by simp [hx, h, Ne.symm hk', Ne.symm hk]⟩
  by_cases hj : j = 1
  · subst j
    obtain ⟨k,hk,hk'⟩ := ex i
    obtain ⟨x,hx⟩ := pair i k
    exact ⟨x, by simp [hx, Ne.symm h, Ne.symm hk', Ne.symm hk]⟩
  obtain ⟨x,hx⟩ := pair i j
  exact ⟨x, by simp [hx, Ne.symm hi, Ne.symm hj, h, Ne.symm h]⟩

theorem finite_index_gaps (A : Subgroup (Parameters r)) [A.FiniteIndex]
    (L : Subgroup (Ambient (Idx (r+3)))) (hA : ∀ a ∈ A, acting r a ∈ L) (i : Blocks r) :
    ∃ (w : Blocks r → ℤ) (hw : ∑ j, w j = 0),
      w 1 = 0 ∧ w (i+1) < w i ∧ diagAct w hw ∈ L := by
  obtain ⟨x, h₁, hlt⟩ := weight_separation i (i+1) (by simp)
  refine ⟨weights (x ^ A.index), weights_zero _, ?_, ?_, hA _ (A.pow_index_mem x)⟩
  · rw [weights_pow, h₁, mul_zero]
  · rw [weights_pow, weights_pow]
    exact mul_lt_mul_of_pos_left hlt (Int.natCast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero))

def restricted (A : Subgroup (Parameters r))
    (L : Subgroup (Ambient (Idx (r+3)))) (hA : ∀ a ∈ A, acting r a ∈ L) : A →* L :=
  ((acting r).comp A.subtype).codRestrict L fun x => hA _ x.property

def indexMap (A : Subgroup (Parameters r)) : Parameters r →* A :=
  (powMonoidHom A.index).codRestrict A (fun x => A.pow_index_mem x)

theorem index_weights_injective (A : Subgroup (Parameters r)) [A.FiniteIndex] :
    Function.Injective (fun x : Parameters r => weights (indexMap A x).val) := by
  intro x y he
  apply weights_injective
  funext i
  have hh : weights (x ^ A.index) i = weights (y ^ A.index) i := congrFun he i
  rw [weights_pow, weights_pow] at hh
  exact mul_left_cancel₀ (Int.natCast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)).ne' hh

theorem readShift_action (a : Parameters r) (x : carrierSet (r+3)) :
    readShift (onCarrier (weights a) x) = shift (a.toAdd 0) (readShift x) := by
  rw [readShift_equivariant, weight_gap]

end BinaryShift
