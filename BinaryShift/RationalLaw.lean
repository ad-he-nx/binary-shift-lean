module

public import BinaryShift.Rational
public import BinaryShift.Laws

@[expose] public section


/-! Theorem 2(iii) for the Haar product law on the embedded compact set. -/

namespace BinaryShift
open Cycle MeasureTheory

variable {s : ℕ} [NeZero s] {η : Fin s → Measure Bits} [∀ i, IsProbabilityMeasure (η i)]

theorem carrierLaw_rationalTranslate_null (hs : 2 ≤ s)
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (ha : ∀ i, AtomlessFuture (η i))
    {M : RationalGroup (Idx s)} (hM : M.Proper) (g h : Ambient (Idx s)) :
    carrierLaw rotationLaw η {x : carrierSet s | x.val ∈ rationalTranslate M g h} = 0 := by
  rw [carrierLaw, parametrization.isClosedEmbedding.measurableEmbedding.map_apply]
  exact rationalTranslate_preimage_null hs hinv ha hM g h

/-- This conclusion also holds for every law absolutely continuous with
respect to the original law, including normalized positive restrictions. -/
theorem ac_rationalTranslate_null (hs : 2 ≤ s)
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (ha : ∀ i, AtomlessFuture (η i))
    {ν : Measure (carrierSet s)} (hν : ν ≪ carrierLaw rotationLaw η)
    {M : RationalGroup (Idx s)} (hM : M.Proper) (g h : Ambient (Idx s)) :
    ν {x : carrierSet s | x.val ∈ rationalTranslate M g h} = 0 :=
  hν (carrierLaw_rationalTranslate_null hs hinv ha hM g h)

end BinaryShift
