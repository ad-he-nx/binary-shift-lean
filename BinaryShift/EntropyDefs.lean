module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Dynamics.Ergodic.Ergodic

@[expose] public section


/-! # Finite-observable definition of Kolmogorov–Sinai entropy

A real number is an upper bound exactly when every finite measurable
observable has upper Shannon entropy rate at most that number. This
formulation uses no assumption on existence of limits or generating sets.
-/
noncomputable section
namespace BinaryShift.Entropy
open MeasureTheory Filter

variable {X α : Type} [MeasurableSpace X]

def H (μ : Measure X) [Fintype α] (f : X → α) : ℝ :=
  ∑ a : α, Real.negMulLog (μ.real (f ⁻¹' {a}))

def names (T : X → X) (f : X → α) (n : ℕ) (x : X) (i : Fin n) : α :=
  f (T^[i.val] x)

def Bound (μ : Measure X) (T : X → X) (h : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : X → α), Measurable f → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, H μ (names T f n) ≤ n * (h + ε)

theorem measurable_names {T : X → X} (ht : Measurable T) [MeasurableSpace α]
    {f : X → α} (hf : Measurable f) (n : ℕ) : Measurable (names T f n) :=
  Measurable.of_eval fun _ => hf.comp (ht.iterate _)

end BinaryShift.Entropy
