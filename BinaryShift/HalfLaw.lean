module

public import BinaryShift.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Topology.Sequences

@[expose] public section


/-!
# Stationary laws and their two halves

A positive atom in the past would give long words of uniformly positive
mass at the origin. A converging subsequence of their extensions forces a
positive atom in the future. Only stationarity, not ergodicity, is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace BinaryShift

/-- Each specified future has zero mass. -/
def AtomlessFuture (η : Measure Bits) : Prop :=
  ∀ w : ℕ → Bool, η {e | ∀ n : ℕ, e (n : ℤ) = w n} = 0

/-- Each specified past, read backwards from time −1, has zero mass. -/
def AtomlessPast (η : Measure Bits) : Prop :=
  ∀ w : ℕ → Bool, η {e | ∀ n : ℕ, e (-(n : ℤ) - 1) = w n} = 0

private def window (x : Bits) (k : ℕ) : Set Bits :=
  {e | ∀ i : Fin k, e (i.val : ℤ) = x (i.val : ℤ)}

private theorem measurable_window (x : Bits) (k : ℕ) : MeasurableSet (window x k) := by
  unfold window
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply (i.val : ℤ)) (measurableSet_singleton _)

private theorem window_antitone (x : Bits) : Antitone (window x) := by
  intro i j hij e he a
  exact he ⟨a.val, a.isLt.trans_le hij⟩

private theorem window_limit {η : Measure Bits} [IsFiniteMeasure η]
    (h : AtomlessFuture η) (x : Bits) : (⨅ k, η (window x k)) = 0 := by
  rw [← (window_antitone x).measure_iInter
    (fun n => (measurable_window x n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  apply measure_mono_null _ (h fun n => x n)
  intro e he n
  exact (mem_iInter.mp he (n + 1)) ⟨n, Nat.lt_succ_self _⟩

private theorem shift_nat_iterate (k : ℕ) : (shift 1)^[k] = shift k := by
  induction k with
  | zero => ext e i; simp
  | succ k ih =>
    funext e
    rw [Function.iterate_succ_apply, ih, Nat.cast_succ, shift_add]

/-- Stationarity converts a past cylinder into a word at the origin.
Compactness is used to pass from the words to a single infinite future. -/
theorem atomlessPast_of_atomlessFuture {η : Measure Bits} [IsProbabilityMeasure η]
    (hinv : MeasurePreserving (shift 1) η η) (h : AtomlessFuture η) : AtomlessPast η := by
  intro w
  let P : Set Bits := {e | ∀ n : ℕ, e (-(n : ℤ) - 1) = w n}
  have hP : MeasurableSet P := by
    unfold P
    rw [setOf_forall]
    exact MeasurableSet.iInter fun n =>
      (measurable_pi_apply (-(n : ℤ) - 1)) (measurableSet_singleton _)
  let u : ℕ → Bits := fun m j => w ((m : ℤ) - j - 1).toNat
  obtain ⟨x, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq u
  change η P = 0
  refine le_zero_iff.mp ?_
  rw [← window_limit h x]
  refine le_iInf fun k => ?_
  have hmatch : ∀ᶠ n in atTop, ∀ i : Fin k, u (φ n) (i.val : ℤ) = x (i.val : ℤ) := by
    apply eventually_all.mpr
    intro i
    have hl := tendsto_pi_nhds.mp hlim (i.val : ℤ)
    exact hl.eventually (mem_nhds_discrete.mpr rfl : {d | d = x (i.val : ℤ)} ∈ 𝓝 _)
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop k).and hmatch).exists
  have hm : k ≤ φ n := hn.trans hφ.le_apply
  have hpres := hinv.iterate (φ n)
  rw [shift_nat_iterate] at hpres
  rw [← hpres.measure_preimage hP.nullMeasurableSet]
  apply measure_mono
  intro e he i
  have hi := i.isLt
  have hd := he (((φ n : ℕ) : ℤ) - i.val - 1).toNat
  rw [shift_apply, show -(((((φ n : ℕ) : ℤ) - i.val - 1).toNat : ℕ) : ℤ) - 1 + φ n =
    (i.val : ℤ) by omega] at hd
  exact hd.trans (hn' i)

/-- A measurable observation that determines a specified half of the sequence
has atomless law whenever that half has atomless law. -/
theorem noAtoms_map_of_separates {η : Measure Bits} {Y : Type*}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {f : Bits → Y} {a : ℕ → ℤ}
    (hf : Measurable f) (hsep : ∀ e e', f e = f e' → ∀ n, e (a n) = e' (a n))
    (h : ∀ w : ℕ → Bool, η {e | ∀ n : ℕ, e (a n) = w n} = 0) :
    NullSingletonClass (η.map f) := by
  constructor
  intro y
  rw [Measure.map_apply hf (measurableSet_singleton y)]
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    exact measure_mono_null (fun e he => hsep e x he) (h fun n => x (a n))
  · have hempty : f ⁻¹' {y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun e he => hy ⟨e, he⟩
    rw [hempty, measure_empty]

theorem noAtoms_map_future {η : Measure Bits} (h : AtomlessFuture η) :
    NullSingletonClass (η.map future) :=
  noAtoms_map_of_separates (a := fun n => (n : ℤ)) continuous_future.measurable
    (fun _ _ he => future_eq_iff.mp he) h

/-- The real witness in the cycle construction has singular law. -/
theorem map_future_mutuallySingular (η : Measure Bits) : η.map future ⟂ₘ volume := by
  have hm := (isCompact_range continuous_future).measurableSet
  apply Measure.MutuallySingular.symm
  refine ⟨range future, hm, volume_range_future, ?_⟩
  rw [Measure.map_apply continuous_future.measurable hm.compl]
  simp

/-- The singularity argument still works after discarding a countable set
of exceptional real values, as in the chart argument of Lemma 1. -/
theorem map_future_mutuallySingular_except {η : Measure Bits} (h : AtomlessFuture η)
    {ν : Measure ℝ} {D : Set ℝ} (hd : D.Countable) (hν : ν (range future \ D) = 0) :
    η.map future ⟂ₘ ν := by
  have hm := (isCompact_range continuous_future).measurableSet
  haveI := noAtoms_map_future h
  apply Measure.MutuallySingular.symm
  refine ⟨range future \ D, hm.diff hd.measurableSet, hν, ?_⟩
  rw [Measure.map_apply continuous_future.measurable (hm.diff hd.measurableSet).compl]
  have hD := hd.measure_zero (η.map future)
  rw [Measure.map_apply continuous_future.measurable hd.measurableSet] at hD
  exact measure_mono_null (fun e he => by
    by_contra hn
    exact he ⟨mem_range_self e, hn⟩) hD

/-- Used with any of the two coding coordinates on a positive section. -/
theorem uncountable_image_of_noAtoms {η : Measure Bits} {Y : Type*}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {f : Bits → Y}
    (hf : Measurable f) (hn : NullSingletonClass (η.map f)) {S : Set Bits} (hS : 0 < η S) :
    ¬ (f '' S).Countable := by
  intro hc
  have hz := hc.measure_zero (η.map f)
  rw [Measure.map_apply hf hc.measurableSet] at hz
  exact hS.ne' (measure_mono_null (subset_preimage_image f S) hz)

end BinaryShift
