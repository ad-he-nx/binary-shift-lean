module

public import BinaryShift.Plane
public import BinaryShift.HalfLaw

@[expose] public section


/-!
Applying plane forcing to a positive section of the binary process (§2.3).
The hypotheses involve the law of the future only. Stationarity gives the
needed past law. There is no independence hypothesis inside a binary process.
-/

namespace BinaryShift

open MeasureTheory Set

theorem noAtoms_map_past [MeasurableSpace ℚ_[3]] [BorelSpace ℚ_[3]]
    {η : Measure Bits} (h : AtomlessPast η) : NullSingletonClass (η.map past) :=
  noAtoms_map_of_separates (a := fun n => -(n : ℤ) - 1) continuous_past.measurable
    (fun _ _ he n => past_inj he (-(n : ℤ) - 1) (by omega)) h

/-- Both coordinates take uncountably many values on every positive section. -/
theorem uncountable_coordinates {η : Measure Bits} [IsProbabilityMeasure η]
    (hinv : MeasurePreserving (shift 1) η η) (h : AtomlessFuture η)
    {S : Set Bits} (hS : 0 < η S) :
    ¬ (future '' S).Countable ∧ ¬ (past '' S).Countable := by
  letI : MeasurableSpace ℚ_[3] := borel ℚ_[3]
  letI : BorelSpace ℚ_[3] := ⟨rfl⟩
  exact ⟨uncountable_image_of_noAtoms continuous_future.measurable (noAtoms_map_future h) hS,
    uncountable_image_of_noAtoms continuous_past.measurable
      (noAtoms_map_past (atomlessPast_of_atomlessFuture hinv h)) hS⟩

/-- If all differences in a positive section land in the closed subgroup
and a positive power of three acts by inverse dilation on its finite axis,
then the entire plane lies in the subgroup. -/
theorem force_plane_of_section {η : Measure Bits} [IsProbabilityMeasure η]
    (hinv : MeasurePreserving (shift 1) η η) (h : AtomlessFuture η)
    {S : Set Bits} (hS : 0 < η S)
    (H : AddSubgroup (ℝ × ℚ_[3])) (hc : IsClosed (H : Set (ℝ × ℚ_[3])))
    (hdiff : ∀ e ∈ S, ∀ f ∈ S, (future e - future f, past e - past f) ∈ H)
    {k : ℕ} (hk : k ≠ 0)
    (hd : ∀ y : ℚ_[3], ((0 : ℝ), 3 ^ k * y) ∈ H → ((0 : ℝ),y) ∈ H) :
    H = ⊤ := by
  obtain ⟨hr, hp⟩ := uncountable_coordinates hinv h hS
  obtain ⟨f, hf⟩ := nonempty_of_measure_ne_zero hS.ne'
  refine force_plane H hc ?_ ?_ (q := (3 : ℚ_[3]) ^ k) ?_ hd
  · intro hcount
    apply hr
    apply (hcount.image (fun t => t + future f)).mono
    rintro _ ⟨e, he, rfl⟩
    refine ⟨future e - future f, ⟨past e - past f, ?_, hdiff e he f hf⟩, sub_add_cancel _ _⟩
    rw [sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le (norm_past_le e) ?_)
    rw [norm_neg]
    exact norm_past_le f
  · have hnot : ¬ (past '' S) ⊆ {past f} := fun hs =>
      hp ((countable_singleton _).mono hs)
    obtain ⟨_, ⟨e, he, rfl⟩, hne⟩ := Set.not_subset.mp hnot
    exact ⟨_, _, hdiff e he f hf, sub_ne_zero.mpr hne⟩
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) norm_three_lt_one hk

end BinaryShift
