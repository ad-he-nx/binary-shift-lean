module

public import BinaryShift.Cycle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Generation by directed edges (Lemma 3)

The matrices are actual transvections in the special linear group. Paths may
repeat vertices. At a repeated endpoint the induction skips the redundant segment.
-/

namespace BinaryShift.Cycle

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- A root element in the indicated matrix group. -/
def root (i j : ι) (h : i ≠ j) (t : K) : SpecialLinearGroup ι K :=
  ⟨transvection i j t, det_transvection_of_ne i j h t⟩

theorem transvection_commutator {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (x y : K) :
    transvection i j x * transvection j k y * transvection i j (-x) *
      transvection j k (-y) = transvection i k (x * y) := by
  have he : transvection i j x * transvection j k y =
      transvection i k (x * y) * transvection j k y * transvection i j x := by
    simp [transvection, Matrix.add_mul, Matrix.mul_add, hjk.symm, hik.symm]
    simp only [add_assoc, add_comm, add_left_comm]
  rw [he, Matrix.mul_assoc _ (transvection i j x), transvection_mul_transvection_same _ _ hij,
    add_neg_cancel, transvection_zero, Matrix.mul_one, Matrix.mul_assoc,
    transvection_mul_transvection_same _ _ hjk, add_neg_cancel, transvection_zero, Matrix.mul_one]

/-- Each reachable pair of distinct vertices provides every root parameter. -/
theorem root_mem_of_path (G : Subgroup (SpecialLinearGroup ι K)) (E : ι → ι → Prop)
    (hE : ∀ i j, E i j → ∀ (h : i ≠ j) (t : K), root i j h t ∈ G)
    {i k : ι} (hp : Relation.ReflTransGen E i k) :
    ∀ (h : i ≠ k) (t : K), root i k h t ∈ G := by
  induction hp with
  | refl => exact fun h => (h rfl).elim
  | @tail j k _ hjk ih =>
    intro h t
    by_cases h₁ : i = j
    · subst j
      exact hE i k hjk h t
    by_cases h₂ : j = k
    · subst j
      exact ih h t
    have eq : root i j h₁ t * root j k h₂ (1 : K) * root i j h₁ (-t) *
        root j k h₂ (-1 : K) = root i k h t := by
      apply Subtype.ext
      change transvection i j t * transvection j k (1 : K) * transvection i j (-t) * transvection j k (-1 : K) = transvection i k t
      simpa only [mul_one] using transvection_commutator h₁ h₂ h t (1 : K)
    rw [← eq]
    exact G.mul_mem (G.mul_mem (G.mul_mem (ih h₁ t) (hE j k hjk h₂ 1))
      (ih h₁ (-t))) (hE j k hjk h₂ (-1))

/-- The diagonal with entries `t` and `t⁻¹` at two prescribed positions. -/
def pair (i j : ι) (t : K) : ι → K :=
  fun a => if a = i then t else if a = j then t⁻¹ else 1

set_option maxHeartbeats 600000 in
theorem pair_as_transvections {i j : ι} (h : i ≠ j) {t : K} (ht : t ≠ 0) :
    diagonal (pair i j t) =
      transvection i j (t - 1) * transvection j i 1 * transvection i j (t⁻¹ - 1) *
        transvection j i (-t) := by
  ext a b
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    subst_vars <;>
    simp_all [pair, Matrix.diagonal_apply, Matrix.one_apply, transvection,
      Matrix.mul_add, Matrix.add_mul, eq_comm] <;> field_simp <;> ring

/-- If a multiplicatively closed property holds of elementary matrices, it
holds of all determinant-one diagonal matrices. The pivot accumulates the
inverse factors, and the determinant fixes its final entry. -/
theorem diagonal_of_transvections (P : Matrix ι ι K → Prop)
    (h₁ : P 1) (hm : ∀ A B, P A → P B → P (A * B))
    (ht : ∀ i j, i ≠ j → ∀ t, P (transvection i j t))
    (d : ι → K) (hd : (diagonal d).det = 1) : P (diagonal d) := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have : diagonal d = 1 := Subsingleton.elim _ _
    rwa [this]
  | inr he =>
    obtain ⟨j⟩ := he
    have pair_ok (i : ι) (h : i ≠ j) (t : K) (ht' : t ≠ 0) :
        P (diagonal (pair i j t)) ∧ (diagonal (pair i j t)).det = 1 := by
      rw [pair_as_transvections h ht']
      constructor
      · exact hm _ _ (hm _ _ (hm _ _ (ht i j h _) (ht j i h.symm _)) (ht i j h _))
          (ht j i h.symm _)
      · simp [Matrix.det_mul, h, h.symm]
    suffices ∀ S : Finset ι, j ∉ S → ∀ v : ι → K, (diagonal v).det = 1 →
        (∀ k, k ≠ j → k ∉ S → v k = 1) → P (diagonal v) by
      exact this (Finset.univ.erase j) (Finset.notMem_erase _ _) d hd
        (fun k hk h => (h (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)).elim)
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ v hv h
      rw [Matrix.det_diagonal, Finset.prod_eq_single_of_mem j (Finset.mem_univ _)
        (fun k _ hk => h k hk (Finset.notMem_empty _))] at hv
      have eq : v = fun _ => 1 := by
        funext k
        by_cases hk : k = j
        · exact hk.symm ▸ hv
        · exact h k hk (Finset.notMem_empty _)
      rwa [eq, Matrix.diagonal_one]
    | @insert i S hi ih =>
      intro hj v hv h
      obtain ⟨hji, hjS⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
      have hv' : ∏ k, v k ≠ 0 := by rw [← Matrix.det_diagonal, hv]; exact one_ne_zero
      have hvi := Finset.prod_ne_zero_iff.mp hv' i (Finset.mem_univ _)
      let v' := fun k => pair i j (v i)⁻¹ k * v k
      have hv'det : (diagonal v').det = 1 := by
        dsimp only [v']
        rw [← Matrix.diagonal_mul_diagonal, Matrix.det_mul,
          (pair_ok i (Ne.symm hji) _ (inv_ne_zero hvi)).2, hv, one_mul]
      have hv'supp : ∀ k, k ≠ j → k ∉ S → v' k = 1 := by
        intro k hk hkS
        by_cases hki : k = i
        · subst k
          simp [v', pair, hvi]
        · simp [v', pair, hki, hk, h k hk (mt Finset.mem_insert.mp (not_or.mpr ⟨hki, hkS⟩))]
      have eq : diagonal (pair i j (v i)) * diagonal v' = diagonal v := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext k
        by_cases hki : k = i
        · subst k
          simp [v', pair, hvi]
        by_cases hkj : k = j
        · subst k
          simp [v', pair, hji, hvi]
        · simp [v', pair, hki, hkj]
      rw [← eq]
      exact hm _ _ (pair_ok i (Ne.symm hji) _ hvi).1 (ih hjS v' hv'det hv'supp)

/-- **Lemma 3**. Root lines along a strongly connected directed graph
generate the entire special linear group over any field. -/
theorem eq_top_of_strongly_connected (G : Subgroup (SpecialLinearGroup ι K))
    (E : ι → ι → Prop) (hconn : ∀ i j, Relation.ReflTransGen E i j)
    (hE : ∀ i j, E i j → ∀ (h : i ≠ j) (t : K), root i j h t ∈ G) :
    G = ⊤ := by
  let P (A : Matrix ι ι K) := ∃ g ∈ G, g.val = A
  have hm : ∀ A B, P A → P B → P (A * B) := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, G.mul_mem ha hb, rfl⟩
  have ht (i j : ι) (h : i ≠ j) (t : K) : P (transvection i j t) :=
    ⟨root i j h t, root_mem_of_path G E hE (hconn i j) h t, rfl⟩
  apply top_unique
  intro g _
  have hg : P g.val := by
    apply Matrix.diagonal_transvection_induction P g.val
    · intro d hd
      exact diagonal_of_transvections P ⟨1, G.one_mem, rfl⟩ hm ht d (hd.trans g.prop)
    · intro t
      exact ht t.i t.j t.hij t.c
    · exact hm
  obtain ⟨a, ha, heq⟩ := hg
  exact (show a = g from Subtype.ext heq) ▸ ha

section Blocks
variable {s : ℕ} [NeZero s]

/-- Every last step can choose either of the two target coordinates. -/
def blockEdge (i j : Idx s) : Prop := i.1 + 1 = j.1

open Fin.NatCast in
theorem block_connected (i j : Idx s) : Relation.ReflTransGen blockEdge i j := by
  have walk (n : ℕ) (b : Bool) :
      Relation.ReflTransGen blockEdge i (i.1 + 1 + (n : Fin s), b) := by
    induction n generalizing b with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact Relation.ReflTransGen.single rfl
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (ih false).tail rfl
  let d := j.1 - (i.1 + 1)
  have he : (d.val : Fin s) = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
  have hp := walk d.val j.2
  rw [he, show i.1 + 1 + d = j.1 from add_sub_cancel _ _] at hp
  exact hp

/-- Full off-diagonal blocks arranged in a single cycle suffice. -/
theorem eq_top_of_blocks (G : Subgroup (SpecialLinearGroup (Idx s) K))
    (h : ∀ (i : Fin s) (a b : Bool) (hne : (i, a) ≠ (i + 1, b)) (t : K),
      root (i, a) (i + 1, b) hne t ∈ G) :
    G = ⊤ := by
  apply eq_top_of_strongly_connected G blockEdge block_connected
  rintro ⟨i, a⟩ ⟨j, b⟩ hij
  change i + 1 = j at hij
  subst j
  exact h i a b

end Blocks

end BinaryShift.Cycle
