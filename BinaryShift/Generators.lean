module

public import BinaryShift.Rotor
public import BinaryShift.Joint

@[expose] public section


/-! The two generators used for ergodicity in §2.2, in every rank. -/

open MeasureTheory Set

noncomputable section
namespace BinaryShift

def firstGenerator (r : ℕ) : Parameters r := Multiplicative.ofAdd (Pi.single 0 1)
def secondGenerator (r : ℕ) : Parameters r := Multiplicative.ofAdd (Pi.single 1 1)

theorem firstGenerator_gap (r : ℕ) :
    weights (firstGenerator r) 0 - weights (firstGenerator r) 1 = 1 := by
  simp [weight_gap, firstGenerator]

theorem secondGenerator_fix (r : ℕ) :
    weights (secondGenerator r) 0 = weights (secondGenerator r) 1 := by
  simp [weight_first, weight_second, secondGenerator]

theorem secondGenerator_rotor (r : ℕ) : weights (secondGenerator r) 1 = 1 := by
  simp [weight_second, secondGenerator]

variable {r : ℕ}

/-- The explicit auxiliary weights are exactly the second column of the
integer weight map. -/
theorem weights_second_eq_aux (r : ℕ) : weights (secondGenerator r) = auxWeight r := by
  have he : rows (secondGenerator r) = auxRow := by
    funext i
    by_cases h : i = 1
    · subst i; simp [auxRow, rows, secondGenerator]
    by_cases h0 : i = 0
    · subst i; simp [auxRow, rows, secondGenerator]
    have hi : i.val ≠ 0 := fun hy => h0 (Fin.ext hy)
    simp only [rows, secondGenerator, auxRow]
    simp [h, h0]
    omega
  rw [weights, he]
  rfl

/-- Every residual digit coordinate moves under the second generator. -/
theorem secondGenerator_gap (j : Fin (r+2)) :
    weights (secondGenerator r) j.succ ≠ weights (secondGenerator r) (j.succ + 1) := by
  rw [weights_second_eq_aux]
  exact sub_ne_zero.mp (aux_gap j)

/-- The ergodicity of the full action reduces to the ergodicity of the
specified first process and of the single auxiliary transformation. -/
theorem carrier_ergodic_of_rest (η : Blocks r → Measure Bits)
    [∀ i, IsProbabilityMeasure (η i)]
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i))
    (ht : Ergodic (shift 1) (η 0))
    (hs : Ergodic (restAct (auxWeight r)) (restLaw rotationLaw η))
    {A : Set (carrierSet (r+3))} (ha : MeasurableSet A)
    (hi : ∀ a : Parameters r, (onCarrier (weights a)) ⁻¹' A = A) :
    carrierLaw rotationLaw η A = 0 ∨ carrierLaw rotationLaw η Aᶜ = 0 := by
  rw [← weights_second_eq_aux] at hs
  exact carrier_joint_zero_one rotationLaw η hinv ht (firstGenerator_gap r) (secondGenerator_fix r)
    hs ha (hi _) (hi _)

end BinaryShift
