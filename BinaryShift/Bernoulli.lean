module

public import BinaryShift.MixingProduct
public import BinaryShift.HalfLaw
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section


/-! The two-sided fair Bernoulli shift and its products with ergodic systems. -/

noncomputable section
namespace BinaryShift
open MeasureTheory Set ProbabilityTheory Filter Function
open scoped ENNReal

def fairCoin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance fairCoin_probability : IsProbabilityMeasure fairCoin := by
  constructor
  simp [fairCoin]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

theorem fairCoin_singleton (b : Bool) : fairCoin {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fairCoin]

def fairBits : Measure Bits := Measure.infinitePi (fun _ : ℤ => fairCoin)

instance fairBits_probability : IsProbabilityMeasure fairBits := by
  unfold fairBits
  infer_instance

theorem fairBits_shift (d : ℤ) : MeasurePreserving (shift d) fairBits fairBits := by
  refine ⟨(continuous_shift _).measurable, ?_⟩
  let e := (Equiv.addRight d).symm
  have he : shift d = ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => Bool) e) := by
    funext x i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change x ((Equiv.addRight d) ((Equiv.addRight d).symm j)) = _
    rw [Equiv.apply_symm_apply]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ => fairCoin) e

theorem fairBits_atomless : AtomlessFuture fairBits := by
  intro w
  let E := {e : Bits | ∀ n : ℕ, e (n : ℤ) = w n}
  have bound (n : ℕ) : fairBits E ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    let F := (Finset.range n).image (fun j : ℕ => (j : ℤ))
    let W := fun j : ℤ => ({w j.toNat} : Set Bool)
    have hsub : E ⊆ Set.pi F W := by
      intro e he j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      simpa only [W, Int.toNat_natCast, mem_singleton_iff] using he k
    refine (measure_mono hsub).trans ?_
    have hcard : F.card = n := by
      unfold F
      rw [Finset.card_image_of_injective _ Nat.cast_injective,
        Finset.card_range]
    rw [fairBits, Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _)]
    simp [fairCoin_singleton, hcard]
  have lim : Tendsto (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_zero_iff.mp (ge_of_tendsto lim (Eventually.of_forall bound))

private theorem shift_iter (d : ℤ) (n : ℕ) : (shift d)^[n] = shift (n*d) := by
  induction n with
  | zero => ext; simp
  | succ n ih =>
    rw [Function.iterate_succ, ih, Nat.cast_succ, add_mul, one_mul]
    exact (funext (shift_add _ _)).symm

private theorem disjoint_late (I : Finset ℤ) {d : ℤ} (hd : d ≠ 0) :
    ∃ N : ℕ, ∀ n > N, Disjoint I (I.image (fun i => i + (n : ℤ) * d)) := by
  obtain ⟨K,hK⟩ := (I.finite_toSet.image Int.natAbs).bddAbove
  refine ⟨K + K, ?_⟩
  intro n hn
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  obtain ⟨j,hj,h⟩ := Finset.mem_image.mp hk'
  have h₁ : k.natAbs ≤ K := hK (mem_image_of_mem _ hk)
  have h₂ : j.natAbs ≤ K := hK (mem_image_of_mem _ hj)
  have h₃ : (n : ℤ) * d = k - j := by omega
  have h₄ := Int.natAbs_sub_le k j
  rw [← h₃, Int.natAbs_mul, Int.natAbs_natCast] at h₄
  have h₅ := Nat.le_mul_of_pos_right n (Int.natAbs_pos.mpr hd)
  omega

theorem independence_late_shift {d : ℤ} (hd : d ≠ 0)
    {B : Set Bits} (hb : B ∈ measurableCylinders (fun _ : ℤ => Bool)) :
    ∃ N : ℕ, ∀ n > N,
      fairBits (B ∩ (shift d)^[n] ⁻¹' Bᶜ) = fairBits B * fairBits Bᶜ := by
  have hm := MeasurableSet.of_mem_measurableCylinders hb
  obtain ⟨I, U, hu, rfl⟩ := (mem_measurableCylinders _).mp hb
  obtain ⟨N,hn⟩ := disjoint_late I hd
  refine ⟨N, fun n hn' => ?_⟩
  let J := I.image (fun i => i + (n : ℤ) * d)
  let f : I → J := fun i => ⟨i.val + (n : ℤ)*d, Finset.mem_image_of_mem _ i.property⟩
  let g : (J → Bool) → (I → Bool) := fun x i => x (f i)
  have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply (f i)
  have hj : iIndepFun (fun (i : ℤ) (x : Bits) => x i) fairBits :=
    iIndepFun_infinitePi (P := fun _ : ℤ => fairCoin) (X := fun _ : ℤ => @id Bool)
      (fun _ => measurable_id)
  have h := hj.indepFun_finset I J (hn n hn') (fun i => measurable_pi_apply i)
  rw [shift_iter, ← (fairBits_shift ((n : ℤ)*d)).measure_preimage hm.compl.nullMeasurableSet]
  exact h.measure_inter_preimage_eq_mul U (g ⁻¹' Uᶜ) hu (hg hu.compl)

/-- Any nonzero power of the Bernoulli shift can be adjoined to an
ergodic probability-preserving system without losing ergodicity. -/
theorem ergodic_prod_fairBits {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (ht : Ergodic T μ) {d : ℤ} (hd : d ≠ 0) :
    Ergodic (Prod.map T (shift d)) (μ.prod fairBits) := by
  apply ergodic_prod_of_independence ht (fairBits_shift d)
    (C := measurableCylinders (fun _ : ℤ => Bool))
  · exact Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite _
      isSetAlgebra_measurableCylinders generateFrom_measurableCylinders.symm
  · exact countable_iUnion (fun I => countable_iUnion fun U =>
      countable_iUnion fun _ => countable_singleton _)
  · exact fun _ h => independence_late_shift hd h

end BinaryShift
