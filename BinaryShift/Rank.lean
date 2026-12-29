module

public import BinaryShift.Padic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Sequences

@[expose] public section


/-!
# Escape and contraction for lower-rank images

The only assumption on the integer weights is that they are injective and
sum to zero. A finite preimage of a neighbourhood of the identity would
force the image of the whole free abelian group to be discrete and faithful.
This simultaneously handles nontrivial kernels and nondiscrete embeddings.
-/

open Filter Topology Set
noncomputable section
namespace BinaryShift

abbrev RankLattice (r : ℕ) := Multiplicative (Fin r → ℤ)

variable {M P : Type*} [Group M] [IsMulTorsionFree M] [Group P]
  [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]

/-- Rank is tested on a subgroup of the target group, before taking cosets. -/
def NoDiscreteCopy (r : ℕ) (H : Subgroup P) : Prop :=
  ¬ ∃ g : RankLattice r →* P, Function.Injective g ∧ DiscreteTopology g.range ∧ g.range ≤ H

/-- A torsion-free source has trivial kernel if the preimage of a
neighbourhood of the identity is finite. The image is then discrete. -/
theorem faithful_discrete_of_finite_preimage (f : M →* P) {U : Set P}
    (hu : U ∈ 𝓝 1) (hf : (f ⁻¹' U).Finite) :
    Function.Injective f ∧ DiscreteTopology f.range := by
  constructor
  · have hker : (f.ker : Set M).Finite := by
      refine hf.subset (fun m hm => ?_)
      change f m ∈ U
      rw [MonoidHom.mem_ker.mp hm]
      exact mem_of_mem_nhds hu
    haveI : Finite f.ker := hker.to_subtype
    apply (MonoidHom.ker_eq_bot_iff f).mp
    rw [Subgroup.eq_bot_iff_forall]
    intro m hm
    obtain ⟨k, hk, hpow⟩ := (isOfFinOrder_of_finite (⟨m, hm⟩ : f.ker)).exists_pow_eq_one
    exact (pow_eq_one_iff_left hk.ne').mp (congrArg Subtype.val hpow)
  · apply discreteTopology_of_isOpen_singleton_one
    apply isOpen_iff_mem_nhds.mpr
    rintro _ rfl
    let V := (f '' (f ⁻¹' U)) \ {1}
    have hv : Vᶜ ∈ 𝓝 (1 : P) :=
      (hf.image f).diff.isClosed.isOpen_compl.mem_nhds (by simp)
    have hsub : (Subtype.val : f.range → P) ⁻¹' (U ∩ Vᶜ) ⊆ {1} := by
      rintro ⟨_, m, rfl⟩ ⟨h, h'⟩
      apply Subtype.ext
      by_contra hn
      exact h' ⟨⟨m, h, rfl⟩, hn⟩
    exact mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (show U ∩ Vᶜ ∈ 𝓝 (↑(1 : f.range) : P) from inter_mem hu hv)) hsub

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Bounded differences of zero-sum weights imply a finite set of parameters. -/
theorem finite_of_bounded_spread {A : Type*} (w : A → ι → ℤ) (hw : Function.Injective w)
    (hz : ∀ a, ∑ i, w a i = 0) {S : Set A} (N : ℕ)
    (hb : ∀ a ∈ S, ∀ i j, w a i - w a j ≤ N) : S.Finite := by
  let I := Icc (-(N : ℤ)) (N : ℤ)
  haveI : Finite I := (finite_Icc _ _).to_subtype
  let B : Set (ι → ℤ) := range fun v : ι → I => fun i => (v i : ℤ)
  have hB : B.Finite := finite_range _
  refine (hB.preimage hw.injOn).subset ?_
  intro a ha
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (f := w a) (g := fun _ => (0 : ℤ))
    Finset.univ_nonempty (by simp [hz])
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le (f := fun _ => (0 : ℤ)) (g := w a)
    Finset.univ_nonempty (by simp [hz])
  have hI : ∀ k, w a k ∈ I := by
    intro k
    have := hb a ha k i
    have := hb a ha j k
    constructor <;> omega
  exact ⟨fun k => ⟨w a k, hI k⟩, rfl⟩

variable [FirstCountableTopology P]

/-- The gap grows on a *single* ordered pair of indices. The chosen sequence
has gap greater than its time index, a convenient bound for contraction. -/
theorem exists_escaping_weights (f : M →* P)
    (hlow : ¬ (Function.Injective f ∧ DiscreteTopology f.range))
    (w : M → ι → ℤ) (hw : Function.Injective w) (hz : ∀ a, ∑ i, w a i = 0) :
    ∃ (i j : ι), i ≠ j ∧ ∃ x : ℕ → M, Tendsto (fun n => f (x n)) atTop (𝓝 1) ∧
      ∀ n : ℕ, (n : ℤ) < w (x n) i - w (x n) j := by
  obtain ⟨U, hU⟩ := (𝓝 (1 : P)).exists_antitone_basis
  have far (n : ℕ) : ∃ a : M, f a ∈ U n ∧ ∃ i j : ι, (n : ℤ) < w a i - w a j := by
    by_contra! h
    exact hlow (faithful_discrete_of_finite_preimage f (hU.mem n)
      (finite_of_bounded_spread w hw hz n h))
  choose a ha i j hij using far
  obtain ⟨⟨i₀, j₀⟩, hInf⟩ := Finite.exists_infinite_fiber (fun n => (i n, j n))
  choose k hk hkn using fun n => (infinite_coe_iff.mp hInf).exists_gt n
  have hgap (n : ℕ) : (n : ℤ) < w (a (k n)) i₀ - w (a (k n)) j₀ := by
    have hpair : (i (k n), j (k n)) = (i₀, j₀) := hk n
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hpair
    rw [← h₁, ← h₂]
    exact lt_trans (Int.ofNat_lt.mpr (hkn n)) (hij (k n))
  have hk' : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n => (hkn n).le) tendsto_id
  refine ⟨i₀, j₀, ?_, fun n => a (k n), (hU.tendsto ha).comp hk', hgap⟩
  rintro rfl
  simpa using hgap 0

omit [FirstCountableTopology P] in
/-- A contracted subgroup in the domain must map to the identity when the
conjugators converge to the identity in the target. -/
theorem kill_by_contraction {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* P) (hc : Continuous φ) {a : ℕ → G} {g : G}
    (ha : Tendsto (fun n => φ (a n)) atTop (𝓝 1))
    (hg : Tendsto (fun n => a n * g * (a n)⁻¹) atTop (𝓝 1)) : φ g = 1 := by
  have h₁ : Tendsto (fun n => φ (a n) * φ g * (φ (a n))⁻¹) atTop (𝓝 (φ g)) := by
    simpa using (ha.mul (tendsto_const_nhds (x := φ g))).mul ha.inv
  have h₂ := (hc.tendsto 1).comp hg
  simp only [Function.comp_def, map_mul, map_inv, map_one] at h₂
  exact tendsto_nhds_unique h₁ h₂

/-- At the finite place any twist of unit norm leaves the contraction
estimate unchanged. -/
theorem padic_contraction {c : ℕ → ℚ_[3]} {d : ℕ → ℤ}
    (hn : ∀ n, ‖c n‖ = ‖(3 : ℚ_[3])‖ ^ d n)
    (hd : ∀ n : ℕ, (n : ℤ) < d n) :
    Tendsto c atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_three_lt_one)
  have hd' := hd n
  rw [hn, ← Int.toNat_of_nonneg (show 0 ≤ d n by omega), zpow_natCast]
  exact pow_le_pow_of_le_one (norm_nonneg _) norm_three_lt_one.le (by omega)

end BinaryShift
