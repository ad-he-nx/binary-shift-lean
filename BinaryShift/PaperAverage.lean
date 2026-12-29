module

public import BinaryShift.AmbientLaw

@[expose] public section


/-! The precise homogeneous average in equation (2). -/
noncomputable section
namespace BinaryShift.Paper
open MeasureTheory
universe u

variable {r : ℕ}

def push (a : G r) (m : Measure (X r)) : Measure (X r) :=
  m.map (fun x => a • x)

theorem push_one (m : Measure (X r)) : push 1 m = m := by
  simp [push]

theorem push_mul (a b : G r) (m : Measure (X r)) :
    push (a * b) m = push a (push b m) := by
  rw [push, push, push, Measure.map_map (continuous_const_smul _).measurable
    (continuous_const_smul _).measurable]
  simp only [Function.comp_def, mul_smul]

/-- The full intersection J ∩ Stab_G(m), viewed as a subgroup of J. -/
def stabilizer (J : Subgroup (G r)) (m : Measure (X r)) : Subgroup J where
  carrier := {a | push a.val m = m}
  one_mem' := push_one m
  mul_mem' := by
    intro a b ha hb
    change push a.val m = m at ha
    change push b.val m = m at hb
    change push (a.val * b.val) m = m
    rw [push_mul, hb, ha]
  inv_mem' := by
    intro a ha
    change push a.val m = m at ha
    change push a.val⁻¹ m = m
    simpa only [← push_mul, inv_mul_cancel, push_one] using congrArg (push a.val⁻¹) ha.symm

/-- Well-defined on the quotient, independently of coset representatives. -/
def translated (J : Subgroup (G r)) (m : Measure (X r)) :
    J ⧸ stabilizer J m → Measure (X r) := by
  refine Quotient.lift (fun a : J => push a.val m) ?_
  intro a b hab
  have he : push (a.val⁻¹ * b.val) m = m := QuotientGroup.leftRel_apply.mp hab
  simpa only [← push_mul, mul_inv_cancel_left] using congrArg (push a.val) he.symm

theorem translated_mk (J : Subgroup (G r)) (m : Measure (X r)) (a : J) :
    translated J m (QuotientGroup.mk a) = push a.val m := rfl

/-- Equation (2) evaluated on arbitrary Borel sets. -/
def AlmostHomogeneous (ν : Measure (X r)) : Prop :=
  ∃ (m : Measure (X r)) (J : Subgroup (G r)), IsProbabilityMeasure m ∧
    IsHomogeneous m ∧ IsClosed (J : Set (G r)) ∧
    letI := borel (J ⧸ stabilizer J m)
    ∃ ρ : Measure (J ⧸ stabilizer J m), IsProbabilityMeasure ρ ∧
      (∀ a : J, MeasurePreserving (fun x => a • x) ρ ρ) ∧
      ∀ E : Set (X r), MeasurableSet E →
        ν E = ∫⁻ q, translated J m q E ∂ρ

theorem AlmostHomogeneous.to_general {ν : Measure (X r)} (h : AlmostHomogeneous ν) :
    IsAlmostHomogeneous ν := by
  obtain ⟨m,J,hm,hh,hJ,ρ,hρ,hi,ha⟩ := h
  letI := borel (J ⧸ stabilizer J m)
  refine ⟨m,J,hm,hh,hJ,stabilizer J m,fun a h => ⟨(continuous_const_smul _).measurable,h⟩,
    ρ,hρ,hi,?_⟩
  intro E hE
  rw [ha E hE]
  apply lintegral_congr
  intro q
  have he : translated J m q = push q.out.val m := by
    rw [← translated_mk, QuotientGroup.out_eq']
  rw [he, push, Measure.map_apply (continuous_const_smul _).measurable hE]

theorem singular_average {μ : Measure (K r)} (h : Obstruction.{u} μ)
    (ν : Measure (X r)) [IsProbabilityMeasure ν] (hν : AlmostHomogeneous ν) :
    ambientLaw μ ⟂ₘ ν := h.singular ν inferInstance hν.to_general

end BinaryShift.Paper
