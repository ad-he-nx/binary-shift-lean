module

public import BinaryShift.Weights
public import BinaryShift.Laws
public import BinaryShift.RotorErgodic

@[expose] public section


/-! Haar rotation and the second generator of §2.2. -/
noncomputable section
namespace BinaryShift
open MeasureTheory Set


variable {r : ℕ}

def auxRow (i : Fin (r+2)) : ℤ := max 1 (i.val : ℤ)

def auxWeight (r : ℕ) : Blocks r → ℤ :=
  Fin.snoc (α := fun _ => ℤ) auxRow (-∑ i : Fin (r+2), auxRow i)

theorem aux_sum (r : ℕ) : ∑ i, auxWeight r i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [auxWeight]

theorem aux_first (r : ℕ) : auxWeight r 0 = 1 := by simp [auxWeight, auxRow]

theorem aux_second (r : ℕ) : auxWeight r 1 = 1 := by
  rw [← show (1 : Fin (r+2)).castSucc = 1 by ext; simp]
  rw [auxWeight, Fin.snoc_castSucc]; simp [auxRow]

theorem aux_gap (j : Fin (r+2)) :
    auxWeight r j.succ - auxWeight r (j.succ + 1) ≠ 0 := by
  have hp : 0 < ∑ i : Fin (r+2), auxRow i := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he (i : Blocks r) (hi : i ≠ 0) : auxWeight r i ≠ auxWeight r (i+1) := by
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.last_add_one, aux_first]
      rw [auxWeight, Fin.snoc_last]
      omega
    | cast i =>
      have h : i.castSucc + 1 = i.succ := Fin.coeSucc_eq_succ
      rw [h, auxWeight, Fin.snoc_castSucc]
      by_cases hl : i.succ = Fin.last (r+2)
      · rw [hl, Fin.snoc_last]
        simp only [auxRow] at hp ⊢
        omega
      · simp only [Fin.ext_iff, Fin.val_succ, Fin.val_last] at hl
        obtain ⟨k,hk⟩ : ∃ k : Fin (r+2), i.succ = k.castSucc :=
          ⟨⟨i.val+1, by omega⟩, rfl⟩
        rw [hk, Fin.snoc_castSucc]
        have hkval : i.val + 1 = k.val := congrArg Fin.val hk
        have hival : i.val ≠ 0 := fun h => hi (Fin.ext h)
        unfold auxRow
        omega
  exact sub_ne_zero.mpr (he _ (Fin.succ_ne_zero j))

end BinaryShift
