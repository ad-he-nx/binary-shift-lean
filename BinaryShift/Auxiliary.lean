module

public import BinaryShift.Bernoulli
public import BinaryShift.Joint
public import BinaryShift.RotorErgodic

@[expose] public section


/-!
# An ergodic auxiliary system

Choose independent fair Bernoulli processes in the remaining blocks.
Each nonzero displacement preserves ergodicity of the existing product,
so a finite induction starts with the ergodic rotation on the compact group.
This choice supplies the ergodicity, support and obstruction results.
-/

noncomputable section
namespace BinaryShift

open MeasureTheory Set Function

def shiftTuple {n : ℕ} (d : Fin n → ℤ) (x : Fin n → Bits) : Fin n → Bits :=
  fun i => shift (d i) (x i)

theorem ergodic_prod_shiftTuple {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (ht : Ergodic T μ)
    (d : Fin n → ℤ) (hd : ∀ i, d i ≠ 0) :
    Ergodic (Prod.map T (shiftTuple d)) (μ.prod (Measure.pi (fun _ : Fin n => fairBits))) := by
  induction n generalizing X with
  | zero =>
    let Y := Fin 0 → Bits
    let ν := Measure.pi (fun _ : Fin 0 => fairBits)
    haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
    let e : (X × Y) ≃ᵐ X :=
      ⟨⟨Prod.fst, fun x => (x, Fin.elim0), fun p => Prod.ext rfl (Subsingleton.elim _ _),
        fun _ => rfl⟩, measurable_fst, measurable_id.prodMk measurable_const⟩
    have hp : MeasurePreserving e (μ.prod ν) μ := measurePreserving_fst
    have hm := (hp.symm e).preErgodic_of_preErgodic_semiconj ht.toPreErgodic
      (f' := Prod.map T (shiftTuple d)) (fun _ => Prod.ext rfl (Subsingleton.elim _ _))
    exact ⟨ht.toMeasurePreserving.prod (measurePreserving_pi _ _
      (f := fun i => shift (d i)) (fun i => fairBits_shift _)), hm⟩
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Bits) 0
    let v := fun i : Fin n => d i.succ
    have ht' := ergodic_prod_fairBits ht (hd 0)
    have hrest := ih ht' v (fun i => hd i.succ)
    have hpi := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => fairBits) 0).symm
    let ν := Measure.pi (fun _ : Fin n => fairBits)
    have hp := ((MeasurePreserving.id μ).prod hpi).comp
      (measurePreserving_prodAssoc μ fairBits ν)
    refine ⟨ht.toMeasurePreserving.prod (measurePreserving_pi _ _
      (f := fun i => shift (d i)) (fun i => fairBits_shift _)), ?_⟩
    apply hp.preErgodic_of_preErgodic_semiconj hrest.toPreErgodic
    rintro ⟨⟨x,b⟩,bs⟩
    refine Prod.ext rfl ?_
    change e.symm (shift (d 0) b, shiftTuple v bs) = shiftTuple d (e.symm (b,bs))
    funext j
    have he (b : Bits) (bs : Fin n → Bits) (i : Fin n) : e.symm (b, bs) i.succ = bs i := by
      rw [← Fin.zero_succAbove i]
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_succAbove]
    cases j using Fin.cases with
    | zero =>
      simp only [e, shiftTuple, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    | succ i =>
      rw [he]
      change _ = shift (d i.succ) (e.symm (b,bs) i.succ)
      rw [he]
      rfl

theorem ergodic_rest_fairBits {n : ℕ} (η : Fin (n+1) → Measure Bits)
    (hη : ∀ i : Fin n, η i.succ = fairBits)
    (w : Fin (n+1) → ℤ) (hw : w 1 = 1)
    (hd : ∀ i : Fin n, w i.succ - w (i.succ + 1) ≠ 0) :
    Ergodic (restAct w) (restLaw rotationLaw η) := by
  let d := fun i : Fin n => w i.succ - w (i.succ + 1)
  have he : restAct w = Prod.map (rotor * ·) (shiftTuple d) := by
    funext p
    simp only [restAct, hw, zpow_one]
    rfl
  rw [he, restLaw, funext hη]
  exact ergodic_prod_shiftTuple rotor_ergodic d hd

end BinaryShift
