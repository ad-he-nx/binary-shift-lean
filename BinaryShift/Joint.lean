module

public import BinaryShift.Laws
public import Mathlib.Dynamics.Ergodic.Ergodic

@[expose] public section


/-!
The ergodicity reduction in §2.2. The auxiliary generator fixes the first
process and is assumed ergodic on the remaining product. A second generator
acts by the ergodic shift on the first process. The proof does not require
the product of arbitrary ergodic transformations to be ergodic.
-/

open MeasureTheory Set

noncomputable section
namespace BinaryShift

/-- Two generators suffice for the zero-one law. -/
theorem joint_zero_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    {T : X → X} {S R : Y → Y}
    (ht : Ergodic T μ) (hr : MeasurePreserving R ν ν) (hs : Ergodic S ν)
    {A : Set (X × Y)} (ha : MeasurableSet A)
    (htr : (Prod.map T R) ⁻¹' A = A) (hid : (Prod.map id S) ⁻¹' A = A) :
    μ.prod ν A = 0 ∨ μ.prod ν Aᶜ = 0 := by
  let B := {x : X | ν (Prod.mk x ⁻¹' A) = 0}
  have hb : MeasurableSet B := (measurable_measure_prodMk_left (ν := ν) ha)
    (measurableSet_singleton 0)
  have he (x : X) : ν (Prod.mk (T x) ⁻¹' A) = ν (Prod.mk x ⁻¹' A) := by
    rw [← hr.measure_preimage (measurable_prodMk_left ha).nullMeasurableSet]
    change ν (Prod.mk x ⁻¹' ((Prod.map T R) ⁻¹' A)) = _
    rw [htr]
  have hi : T ⁻¹' B = B := by
    ext x
    change ν (Prod.mk (T x) ⁻¹' A) = 0 ↔ ν (Prod.mk x ⁻¹' A) = 0
    rw [he x]
  rcases ht.toPreErgodic.measure_self_or_compl_eq_zero hb.nullMeasurableSet (by rw [hi]) with hz | hz
  · right
    refine Measure.measure_prod_null_of_ae_null ha.compl (ae_iff.mpr ?_)
    apply measure_mono_null _ hz
    intro x hx
    have hinv : S ⁻¹' (Prod.mk x ⁻¹' A) = Prod.mk x ⁻¹' A := by
      change Prod.mk x ⁻¹' ((Prod.map id S) ⁻¹' A) = _
      rw [hid]
    have hsec := hs.toPreErgodic.measure_self_or_compl_eq_zero
      (measurable_prodMk_left ha).nullMeasurableSet (by rw [hinv])
    exact hsec.resolve_right (fun hc => hx hc)
  · left
    exact Measure.measure_prod_null_of_ae_null ha (ae_iff.mpr hz)

variable {n : ℕ}

/-- Auxiliary coordinates with the original first process removed. -/
abbrev Rest (n : ℕ) := rotations × (Fin n → Bits)

def restLaw (μ : Measure rotations) (η : Fin (n+1) → Measure Bits) :
    Measure (Rest n) := μ.prod (Measure.pi fun j => η j.succ)

def restAct (w : Fin (n+1) → ℤ) (p : Rest n) : Rest n :=
  (rotor ^ (w 1) * p.1, fun j => shift (w j.succ - w (j.succ + 1)) (p.2 j))

def reassemble (p : Bits × Rest n) : Model (n+1) :=
  (p.2.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Bits) 0).symm
    (p.1, p.2.2))

theorem reassemble_zero (p : Bits × Rest n) : (reassemble p).2 0 = p.1 := by
  simp only [reassemble, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_apply_same]

theorem reassemble_succ (p : Bits × Rest n) (i : Fin n) : (reassemble p).2 i.succ = p.2.2 i := by
  rw [← Fin.zero_succAbove i]
  simp only [reassemble, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_apply_succAbove]

theorem reassemble_equivariant (w : Fin (n+1) → ℤ) (p : Bits × Rest n) :
    reassemble (Prod.map (shift (w 0 - w 1)) (restAct w) p) = modelAct w (reassemble p) := by
  refine Prod.ext rfl ?_
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [reassemble_zero]
    simp only [Prod.map_fst, modelAct, zero_add, reassemble_zero]
  | succ i =>
    rw [reassemble_succ]
    simp only [Prod.map_snd, modelAct, restAct, reassemble_succ]

variable (μ : Measure rotations) [IsProbabilityMeasure μ]
    (η : Fin (n+1) → Measure Bits) [∀ i, IsProbabilityMeasure (η i)]

instance restLaw_probability : IsProbabilityMeasure (restLaw μ η) := by
  unfold restLaw
  infer_instance

theorem measurePreserving_reassemble :
    MeasurePreserving reassemble ((η 0).prod (restLaw μ η)) (μ.prod (Measure.pi η)) := by
  let ν := Measure.pi fun j : Fin n => η j.succ
  have hm := (measurePreserving_piFinSuccAbove η 0).symm
  rw [Fin.succAbove_zero] at hm
  exact ((MeasurePreserving.id μ).prod hm).comp ((measurePreserving_prodAssoc μ (η 0) ν).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)).comp
      (measurePreserving_prodAssoc (η 0) μ ν).symm))

variable [μ.IsMulLeftInvariant]

theorem measurePreserving_restAct
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (w : Fin (n+1) → ℤ) :
    MeasurePreserving (restAct w) (restLaw μ η) (restLaw μ η) :=
  (measurePreserving_mul_left μ (rotor ^ (w 1))).prod
    (measurePreserving_pi (fun j : Fin n => η j.succ) (fun j : Fin n => η j.succ)
      (f := fun j => shift (w j.succ - w (j.succ + 1)))
      (fun j => measurePreserving_shift (hinv j.succ) _))

/-- If one generator acts as the shift on the prescribed process, and a
second generator fixing this process is ergodic on the remaining product,
then the two generators are jointly ergodic on the compact carrier. -/
theorem carrier_joint_zero_one
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i))
    (ht : Ergodic (shift 1) (η 0)) {v w : Fin (n+1) → ℤ}
    (hv : v 0 - v 1 = 1) (hw : w 0 = w 1) (hs : Ergodic (restAct w) (restLaw μ η))
    {A : Set (carrierSet (n+1))} (ha : MeasurableSet A)
    (hva : (onCarrier v) ⁻¹' A = A) (hwa : (onCarrier w) ⁻¹' A = A) :
    carrierLaw μ η A = 0 ∨ carrierLaw μ η Aᶜ = 0 := by
  let f : Bits × Rest n → carrierSet (n+1) := parametrization ∘ reassemble
  have hm : MeasurePreserving f ((η 0).prod (restLaw μ η)) (carrierLaw μ η) :=
    (measurePreserving_parametrization μ η).comp (measurePreserving_reassemble μ η)
  have he (u : Fin (n+1) → ℤ) (hu : (onCarrier u) ⁻¹' A = A) :
      (Prod.map (shift (u 0 - u 1)) (restAct u)) ⁻¹' (f ⁻¹' A) = f ⁻¹' A := by
    have hc : f ∘ Prod.map (shift (u 0 - u 1)) (restAct u) = (onCarrier u) ∘ f := by
      funext p
      simp only [f, Function.comp_apply, reassemble_equivariant, onCarrier,
        Homeomorph.symm_apply_apply]
    rw [← preimage_comp, hc, preimage_comp, hu]
  have hv' := he v hva
  have hw' := he w hwa
  rw [hv] at hv'
  rw [hw, sub_self, show shift 0 = id from funext shift_zero] at hw'
  have hj := joint_zero_one ht (measurePreserving_restAct μ η hinv v) hs
    (hm.measurable ha) hv' hw'
  rw [hm.measure_preimage ha.nullMeasurableSet, ← preimage_compl,
    hm.measure_preimage ha.compl.nullMeasurableSet] at hj
  exact hj

end BinaryShift
