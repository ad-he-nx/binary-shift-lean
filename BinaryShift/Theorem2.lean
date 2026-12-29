module

public import BinaryShift.Conclusion
public import BinaryShift.PaperDynamics
public import BinaryShift.PaperSpectrum

@[expose] public section


/-!
# Theorem 2 of *Counterexamples to a conjecture of Einsiedler and Lindenstrauss*

The rank is R = r + 2. The parameter r ranges over all natural numbers.
The dimension is 2R + 2. In particular, r = 0 gives the example in SL₆.

* `Geometry` in Conclusion.lean specifies the common group, compact set,
  continuous binary factor, and compactly supported smooth observable.
* `Realizes` and `Obstruction` in Main.lean give the laws, ergodicity,
  entropy, orbit, factor and singularity conclusions and their persistence.
* `PurePointSpectrum` in PaperSpectrum.lean is the dense span of simultaneous
  eigenvectors in complex L². `DiscreteSpectrum` also gives compact orbit closures.
* `StrictLaw` in Strict.lean requires every orbit in the support to be dense
  there and uniqueness among invariant probabilities carried by the support.
-/

namespace BinaryShift
open MeasureTheory Entropy
universe u

/-- All conclusions of Theorem 2, with a specific extension for each input.
The same objects `acting r`, `K r`, `translate` and `readShift` occur throughout. -/
theorem theorem2 (r : ℕ) :
    (∃ F : X r → ℝ, Geometry r F) ∧
    (∀ (η : Measure Bits) [IsProbabilityMeasure η],
      Ergodic (shift 1) η → AtomlessFuture η → Realizes.{u} η (realization r η)) ∧
    ∃ η : Measure Bits, IsProbabilityMeasure η ∧ Ergodic (shift 1) η ∧ AtomlessFuture η ∧
      Realizes.{u} η (realization r η) ∧
      DiscreteSpectrum (realization r η) translate ∧
      (∀ a : Parameters r, ks (realization r η) (translate a) = 0) ∧
      PurePointSpectrum (realization r η) translate ∧
      StrictLaw translate (realization r η) := by
  obtain ⟨θ, hd, _⟩ := exists_independent_first r
  obtain ⟨hg,hr⟩ := cycle_construction.{u} r
  obtain ⟨he,hsp,hz⟩ := zero_example.{u} r hd
  exact ⟨hg,hr,circleLaw θ,inferInstance,ergodic_circleLaw_of_dense hd,
    circleLaw_atomless hd,he,hsp,hz,circle_purePoint r hd,circle_strict r hd⟩

end BinaryShift
