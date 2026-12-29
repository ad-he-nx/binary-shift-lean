module

public import BinaryShift.Auxiliary
public import BinaryShift.Generators

@[expose] public section


/-! A concrete ergodic extension of each prescribed ergodic binary process. -/

noncomputable section
namespace BinaryShift
open MeasureTheory

def processFamily (r : ℕ) (η : Measure Bits) (i : Blocks r) : Measure Bits :=
  if i = 0 then η else fairBits

variable {r : ℕ} {η : Measure Bits}

@[simp] theorem processFamily_zero (r : ℕ) (η : Measure Bits) :
    processFamily r η 0 = η := by simp [processFamily]

@[simp] theorem processFamily_succ (j : Fin (r+2)) :
    processFamily r η j.succ = fairBits := by simp [processFamily]

instance processFamily_probability [IsProbabilityMeasure η] (i : Blocks r) :
    IsProbabilityMeasure (processFamily r η i) := by
  unfold processFamily
  split <;> infer_instance

theorem processFamily_stationary (h : MeasurePreserving (shift 1) η η) (i : Blocks r) :
    MeasurePreserving (shift 1) (processFamily r η i) (processFamily r η i) := by
  unfold processFamily
  split
  · exact h
  · exact fairBits_shift _

theorem processFamily_atomless (h : AtomlessFuture η) (i : Blocks r) :
    AtomlessFuture (processFamily r η i) := by
  unfold processFamily
  split
  · exact h
  · exact fairBits_atomless

theorem processFamily_rest (r : ℕ) (η : Measure Bits) :
    Ergodic (restAct (auxWeight r)) (restLaw rotationLaw (processFamily r η)) :=
  ergodic_rest_fairBits _ processFamily_succ _ (aux_second r) aux_gap

/-- The diagonal action has the zero-one property under this actual extension.
No assumption on the auxiliary dynamics remains. -/
theorem carrier_ergodic [IsProbabilityMeasure η] (ht : Ergodic (shift 1) η)
    {A : Set (carrierSet (r+3))} (ha : MeasurableSet A)
    (hi : ∀ a : Parameters r, (onCarrier (weights a)) ⁻¹' A = A) :
    carrierLaw rotationLaw (processFamily r η) A = 0 ∨
    carrierLaw rotationLaw (processFamily r η) Aᶜ = 0 :=
  carrier_ergodic_of_rest _ (processFamily_stationary ht.toMeasurePreserving)
    (by simpa only [processFamily_zero] using ht) (processFamily_rest r η) ha hi

/-- A concrete ergodic input process for the construction. -/
theorem fairBits_ergodic : Ergodic (shift 1) fairBits := by
  have hp : MeasurePreserving Prod.snd (rotationLaw.prod fairBits) fairBits :=
    measurePreserving_snd
  exact ⟨fairBits_shift _, hp.preErgodic_of_preErgodic_semiconj
    (ergodic_prod_fairBits rotor_ergodic (d := 1) one_ne_zero).toPreErgodic (fun _ => rfl)⟩

end BinaryShift
