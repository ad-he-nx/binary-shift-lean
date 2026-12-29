module

public import BinaryShift.Action
public import BinaryShift.Local
public import BinaryShift.Generation
public import BinaryShift.Rank

@[expose] public section


/-!
# The kernel of a lower-rank factor map

One finite-place root contracts along the sequence from Rank.lean. A
commutator argument first propagates its trivial image to a full row, then
to a full column, and finally to all other elementary lines.
-/
noncomputable section
namespace BinaryShift

open Cycle Matrix Filter Topology
section Propagation

variable {ι K P : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Group P]

private theorem root_neg {i j : ι} (h : i ≠ j) (t : K) :
    root i j h (-t) = (root i j h t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change transvection i j (-t) * transvection i j t = (1 : Matrix ι ι K)
  rw [transvection_mul_transvection_same _ _ h, neg_add_cancel, transvection_zero]

private theorem commutator_kills (f : SpecialLinearGroup ι K →* P) {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (he : (∀ t, f (root i j hij t) = 1) ∨ (∀ t, f (root j k hjk t) = 1)) :
    ∀ t, f (root i k hik t) = 1 := by
  intro t
  have hc : root i j hij t * root j k hjk (1 : K) * root i j hij (-t) *
      root j k hjk (-1 : K) = root i k hik t := by
    apply Subtype.ext
    change transvection i j t * transvection j k (1 : K) * transvection i j (-t) * transvection j k (-1 : K) = transvection i k t
    simpa only [mul_one] using transvection_commutator hij hjk hik t (1 : K)
  rw [← hc, root_neg, root_neg]
  rcases he with h | h <;> simp [h]

/-- Every homomorphism killing one elementary line kills the whole special
linear group in dimension at least three. `k` witnesses a third coordinate. -/
theorem kill_group_of_kill_root (f : SpecialLinearGroup ι K →* P)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : ∀ t, f (root i j hij t) = 1) :
    ∀ g, f g = 1 := by
  have row (b : ι) (h : i ≠ b) : ∀ t, f (root i b h t) = 1 := by
    by_cases hj : j = b
    · subst b; exact he
    exact commutator_kills f hij hj h (.inl he)
  have col (a : ι) (h : a ≠ i) : ∀ t, f (root a i h t) = 1 := by
    obtain ⟨b, hb, hab⟩ : ∃ b, i ≠ b ∧ a ≠ b := by
      by_cases haj : a = j
      · subst a; exact ⟨k, hik, hjk⟩
      exact ⟨j, hij, haj⟩
    exact commutator_kills f hab hb.symm h (.inl (commutator_kills f h hb hab (.inr (row b hb))))
  have hker : f.ker = ⊤ := by
    refine eq_top_of_strongly_connected f.ker (fun _ _ => True)
      (fun _ _ => Relation.ReflTransGen.single trivial) ?_
    intro a b _ hab t
    rw [MonoidHom.mem_ker]
    by_cases ha : a = i
    · subst a; exact row b hab t
    by_cases hb : b = i
    · subst b; exact col a hab t
    exact commutator_kills f ha (Ne.symm hb) hab (.inl (col a ha)) t
  exact fun g => MonoidHom.mem_ker.mp (show g ∈ f.ker by rw [hker]; trivial)

end Propagation

section Diagonal

variable {s : ℕ}

private theorem root_continuous {i j : Idx s} (h : i ≠ j) :
    Continuous (root (K := ℚ_[3]) i j h) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro a b
  simp only [transvection, Matrix.add_apply, Matrix.single, Matrix.of_apply]
  split <;> fun_prop

private theorem conjugate_root {i j : Idx s} (h : i ≠ j) (t : ℚ_[3]) {g : LocalSL s}
    {d : Idx s → ℚ_[3]} (hd : g.val = diagonal d) (hj : d j ≠ 0) :
    g * root i j h t * g⁻¹ = root i j h (d i / d j * t) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  change g.val * transvection i j t = transvection i j (d i / d j * t) * g.val
  rw [hd, transvection, transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul]
  congr 1
  ext a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ha : i = a
  · subst a
    by_cases hb : j = b
    · subst b; simp; field_simp
    · simp [Matrix.single, hb]
  · simp [Matrix.single, ha]

private theorem three_snd_zpow (n : ℤ) :
    (↑(three ^ n) : Places).2 = (3 : ℚ_[3]) ^ n := by
  let p := Units.map (RingHom.snd ℝ ℚ_[3]).toMonoidHom
  change (↑(p (three ^ n)) : ℚ_[3]) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem unit_norm_at_three (u : rotations) : ‖(unitAtThree u).val.2‖ = 1 := by
  exact PadicInt.isUnit_iff.mp u.val.isUnit

/-- Only the non-inverted coordinate of each block will be needed. -/
theorem finite_diagonal [NeZero s] (w : Fin s → ℤ) (hz : ∑ i, w i = 0) :
    ∃ d : Idx s → ℚ_[3], (finiteMap (diagAct w hz)).val = diagonal d ∧
      ∀ i, ‖d (i, false)‖ = ‖(3 : ℚ_[3])‖ ^ w i := by
  let u := unitAtThree (rotor ^ (w 1))
  let d : Idx s → Places := fun i =>
    (↑(three ^ w i.1) : Places) * twistEntry u i
  have he : (diagAct w hz).val = diagonal d := by
    change D three w * diagonal (twistEntry u) = _
    rw [D, Matrix.diagonal_mul_diagonal]
  refine ⟨fun i => (d i).2, ?_, ?_⟩
  · ext i j
    rw [finiteMap_apply, he, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split <;> rfl
  · intro i
    have hp (x : Places) (n : ℕ) : (x ^ n).2 = x.2 ^ n := map_pow (RingHom.snd ℝ ℚ_[3]) x n
    simp only [d, twistEntry, Bool.false_eq_true, ite_false, Prod.snd_mul, hp,
      three_snd_zpow, norm_mul, norm_zpow, norm_pow, u, unit_norm_at_three, one_pow, mul_one]

end Diagonal

section LowerRank

variable {s r : ℕ} [NeZero s] {L : Subgroup (Ambient (Idx s))}
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [FirstCountableTopology P]

private theorem contract_along (a : ℕ → Ambient (Idx s))
    (w : ℕ → Fin s → ℤ) (hz : ∀ n, ∑ i, w n i = 0)
    (ha : ∀ n, a n = diagAct (w n) (hz n))
    {i j : Fin s} (h : (i, false) ≠ (j, false))
    (hgap : ∀ n : ℕ, (n : ℤ) < w n i - w n j) (t : ℚ_[3]) :
    Tendsto (fun n => a n * finiteLift (root (i, false) (j, false) h t) * (a n)⁻¹)
      atTop (𝓝 1) := by
  choose d hd hd' using fun n => finite_diagonal (w n) (hz n)
  have hh (n) : (finiteMap (a n)).val = diagonal (d n) := by rw [ha]; exact hd n
  have hn : ‖(3 : ℚ_[3])‖ ≠ 0 := norm_ne_zero_iff.mpr (by norm_num)
  have hj (n) : d n (j, false) ≠ 0 := by
    rw [← norm_ne_zero_iff, hd']
    exact zpow_ne_zero _ hn
  let c := fun n => d n (i, false) / d n (j, false)
  have hnorm (n) : ‖c n‖ = ‖(3 : ℚ_[3])‖ ^ (w n i - w n j) := by
    rw [show c n = _ from rfl, norm_div, hd', hd', zpow_sub₀ hn]
  have hc : Tendsto (fun n => c n * t) atTop (𝓝 0) := by
    simpa using (padic_contraction hnorm hgap).mul (tendsto_const_nhds (x := t))
  have hr := ((continuous_finiteLift.comp (root_continuous h)).tendsto 0).comp hc
  have hr0 : root (i, false) (j, false) h (0 : ℚ_[3]) = 1 :=
    Subtype.ext (transvection_zero _ _)
  simp only [Function.comp_def, hr0, map_one] at hr
  simp only [conjugate_finiteLift, conjugate_root h t (hh _) (hj _)]
  exact hr

/-- For *any* subgroup supporting the entire finite place, any faithful
weight parametrization of the acting sublattice, and any continuous image
with no discrete rank-`r` subgroup, the entire finite place dies in the
image. No assumption on a factor's target stabilizer is needed here. -/
theorem kills_finite_place (f : RankLattice r →* L)
    (w : RankLattice r → Fin s → ℤ) (hinj : Function.Injective w)
    (hz : ∀ a, ∑ i, w a i = 0) (hw : ∀ a, (f a).val = diagAct (w a) (hz a))
    (hL : (realMap (s := s)).ker ≤ L) (φ : L →* P) (hc : Continuous φ)
    (hlow : NoDiscreteCopy r (φ.comp f).range)
    (g : L) (hg : realMap g.val = 1) : φ g = 1 := by
  have hsmall : ¬ (Function.Injective (φ.comp f) ∧ DiscreteTopology (φ.comp f).range) :=
    fun h => hlow ⟨φ.comp f, h.1, h.2, le_rfl⟩
  obtain ⟨i, j, hne, x, hx, hgap⟩ := exists_escaping_weights (φ.comp f) hsmall w hinj hz
  let inc : LocalSL s →* L :=
    finiteLift.codRestrict L fun y => hL (MonoidHom.mem_ker.mpr (realMap_finiteLift y))
  have hij : (i, false) ≠ (j, false) := by simp [hne]
  have hroot (t : ℚ_[3]) : (φ.comp inc) (root (i, false) (j, false) hij t) = 1 := by
    apply kill_by_contraction φ hc (a := fun n => f (x n)) hx
    apply tendsto_subtype_rng.mpr
    exact contract_along (fun n => (f (x n)).val) (fun n => w (x n)) (fun n => hz (x n))
      (fun n => hw (x n)) hij hgap t
  have all := kill_group_of_kill_root (φ.comp inc) (k := (i, true)) hij
    (by simp) (by simp) hroot
  have he : inc (finiteMap g.val) = g := by
    apply Subtype.ext
    apply two_place_ext
    · exact (realMap_finiteLift _).trans hg.symm
    · exact finiteMap_finiteLift _
  rw [← he]
  exact all _

end LowerRank
end BinaryShift
