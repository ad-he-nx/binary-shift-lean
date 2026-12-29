module

public import BinaryShift.Contraction

@[expose] public section


/-!
# From a vanishing finite-place homomorphism to a constant factor

Project the diagonal arithmetic parameters to the real coordinate. The real
projections of the approximants converge, although their finite projections
need not. Killing the finite-place group allows the argument to use only the
real projections before invoking closedness of the target stabilizer.
-/

open Filter Topology
noncomputable section
namespace BinaryShift
open Cycle

/-- Truncate below at the `n`th ternary place, using the same numerator at
both places of the diagonal arithmetic embedding. -/
def ternaryApprox (x : ℝ) (n : ℕ) : Places := frac3 ⌊x * 3 ^ n⌋ n

theorem ternaryApprox_mem (x : ℝ) (n : ℕ) : ternaryApprox x n ∈ integers :=
  mem_integers.mpr ⟨_, _, rfl⟩

theorem ternaryApprox_tendsto (x : ℝ) :
    Tendsto (fun n => (ternaryApprox x n).1) atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num))
  have hp : (0 : ℝ) < 3 ^ n := by positivity
  change ‖(⌊x * 3 ^ n⌋ : ℝ) / 3 ^ n - x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr
    (Int.floor_le _))), one_div_pow, neg_sub, le_div_iff₀ hp,
    sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith [Int.lt_floor_add_one (x * 3 ^ n)]

theorem dense_real_parameters {s : ℕ} :
    DenseRange (fun z : Fin s → integers => fun i => (z i : Places).1) := by
  intro x
  have ht : Tendsto (fun n => fun i => (ternaryApprox (x i) n).1) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr (fun i => ternaryApprox_tendsto (x i))
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
  exact ⟨fun i => ⟨_, ternaryApprox_mem (x i) n⟩, rfl⟩

variable {s r : ℕ} [NeZero s] {L : Subgroup (Ambient (Idx s))}
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [FirstCountableTopology P]

omit [IsTopologicalGroup P] [T2Space P] [FirstCountableTopology P] in
theorem stabilizer_of_finite_kernel
    (hU : ∀ z : Fin s → Places, unipotent z ∈ L)
    (φ : L →* P) (hc : Continuous φ)
    (hk : ∀ g : L, realMap g.val = 1 → φ g = 1)
    (B : Subgroup P) (hb : IsClosed (B : Set P))
    (hB : ∀ g : L, g.val ∈ lattice (Idx s) → φ g ∈ B) :
    ∀ g : L, (∃ x : Fin s → ℝ, realMap g.val = unipotent x) → φ g ∈ B := by
  have he {g g' : L} (h : realMap g.val = realMap g'.val) : φ g = φ g' := by
    apply inv_mul_eq_one.mp
    rw [← map_inv, ← map_mul]
    apply hk
    change realMap (g.val⁻¹ * g'.val) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  let R : (Fin s → ℝ) → L := fun x => ⟨_, hU (fun i => (x i, 0))⟩
  have hr (x : Fin s → ℝ) : realMap (R x).val = unipotent x :=
    real_unipotent _
  have hR : Continuous R :=
    (continuous_unipotent.comp (continuous_pi (fun i =>
       (continuous_apply i).prodMk continuous_const))).subtype_mk _
  rintro g ⟨x, hx⟩
  rw [he (hx.trans (hr x).symm)]
  refine DenseRange.induction_on dense_real_parameters x (hb.preimage (hc.comp hR)) ?_
  intro z
  let V : L := ⟨_, hU (fun i => (z i : Places))⟩
  have hz : realMap (R (fun i => (z i : Places).1)).val = realMap V.val :=
    (hr _).trans (real_unipotent _).symm
  rw [he hz]
  exact hB V (unipotent_mem fun i => (z i).property)

/-- The factor obstruction at the base coset of the lattice. -/
theorem lower_rank_factor (f : RankLattice r →* L)
    (w : RankLattice r → Fin s → ℤ) (hinj : Function.Injective w)
    (hz : ∀ a, ∑ i, w a i = 0) (hw : ∀ a, (f a).val = diagAct (w a) (hz a))
    (hL : (realMap (s := s)).ker ≤ L)
    (hU : ∀ z : Fin s → Places, unipotent z ∈ L)
    (φ : L →* P) (hc : Continuous φ)
    (hlow : NoDiscreteCopy r (φ.comp f).range)
    (B : Subgroup P) (hb : IsClosed (B : Set P))
    (hB : ∀ g : L, g.val ∈ lattice (Idx s) → φ g ∈ B) :
    ∀ g : L, (∃ x : Fin s → ℝ, realMap g.val = unipotent x) → φ g ∈ B :=
  stabilizer_of_finite_kernel hU φ hc
    (kills_finite_place f w hinj hz hw hL φ hc hlow) B hb hB

/-- For an arbitrary basepoint `xΓ`, choose `m` carrying it to `Γ`. The
factor law at `xΓ` then takes the single value `φ m B` on the carrier.
The statement quantifies over *every* representative `l` in the orbit. -/
theorem lower_rank_factor_on_carrier (f : RankLattice r →* L)
    (w : RankLattice r → Fin s → ℤ) (hinj : Function.Injective w)
    (hz : ∀ a, ∑ i, w a i = 0) (hw : ∀ a, (f a).val = diagAct (w a) (hz a))
    (hD : ∀ g : Ambient (Idx s), (∃ z : Fin s → ℝ, realMap g = unipotent z) → g ∈ L)
    (φ : L →* P) (hc : Continuous φ)
    (hlow : NoDiscreteCopy r (φ.comp f).range)
    (B : Subgroup P) (hb : IsClosed (B : Set P))
    (x : Ambient (Idx s)) (m : L) (hm : m.val * x ∈ lattice (Idx s))
    (hB : ∀ l : L, x⁻¹ * l.val * x ∈ lattice (Idx s) → φ l ∈ B) :
    ∀ l : L, (QuotientGroup.mk (l.val * x) : Space (Idx s)) ∈ carrierSet s →
      (QuotientGroup.mk (φ m) : P ⧸ B) = QuotientGroup.mk (φ l) := by
  let ψ : L →* P := ((MulAut.conj (φ m))⁻¹).toMonoidHom.comp φ
  have he (v : L) : ψ v = φ m⁻¹ * φ v * φ m := by
    change (MulAut.conj (φ m))⁻¹ (φ v) = _
    rw [MulAut.conj_inv_apply, map_inv]
  have hψ : Continuous ψ := by
    change Continuous (fun v => ψ v)
    simp_rw [he]
    exact (continuous_const.mul hc).mul continuous_const
  have hL : (realMap (s := s)).ker ≤ L := fun g hg =>
    hD g ⟨0, (MonoidHom.mem_ker.mp hg).trans unipotent_zero.symm⟩
  have hU (z : Fin s → Places) : unipotent z ∈ L := hD _ ⟨_, real_unipotent z⟩
  have hk (g : L) (hg : realMap g.val = 1) : ψ g = 1 := by
    rw [he, kills_finite_place f w hinj hz hw hL φ hc hlow g hg, map_inv,
      mul_one, inv_mul_cancel]
  have hB' (g : L) (hg : g.val ∈ lattice (Idx s)) : ψ g ∈ B := by
    rw [he, ← map_mul, ← map_mul]
    apply hB
    change x⁻¹ * (m.val⁻¹ * g.val * m.val) * x ∈ lattice (Idx s)
    simpa only [_root_.mul_inv_rev, mul_assoc] using
      (lattice (Idx s)).mul_mem ((lattice _).inv_mem hm) ((lattice _).mul_mem hg hm)
  rintro l ⟨p, hp⟩
  have hp' : representative p ∈ L := hD _ ⟨_, real_representative p⟩
  let y : L := ⟨_, hp'⟩
  have hy : ψ y ∈ B := stabilizer_of_finite_kernel hU ψ hψ hk B hb hB' y
    ⟨_, real_representative p⟩
  have ht : φ (m⁻¹ * y⁻¹ * l) ∈ B := by
    apply hB
    have hΓ : y.val⁻¹ * (l.val * x) ∈ lattice (Idx s) := coset_eq.mp hp
    change x⁻¹ * (m.val⁻¹ * y.val⁻¹ * l.val) * x ∈ lattice (Idx s)
    simpa only [_root_.mul_inv_rev, mul_assoc] using
      (lattice (Idx s)).mul_mem ((lattice _).inv_mem hm) hΓ
  apply QuotientGroup.eq.mpr
  simpa [he, mul_assoc] using B.mul_mem hy ht

end BinaryShift
