module

public import BinaryShift.Generation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section


/-!
# Four independent characters on each edge

An annihilator of the twisted directions would give a polynomial vanishing at
infinitely many distinct units. Clearing the negative powers only requires one
scalar per direction. The subgroup argument uses additive closure on one
off-diagonal block and does not assume that the subgroup is a vector space.
-/

namespace BinaryShift.Cycle
open Matrix Polynomial

variable {K : Type*} [Field K]

/-- Distinct powers, rescaled by nonzero coefficients, span the full coordinate
space over every infinite set of parameters. -/
theorem span_powers {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℕ)
    (he : Function.Injective e) (c : ι → K) (hc : ∀ i, c i ≠ 0)
    (S : Set Kˣ) (hS : S.Infinite) :
    Submodule.span K ((fun u : Kˣ => fun i => c i * (u : K) ^ e i) '' S) = ⊤ := by
  by_contra h
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let a := fun i => c i * f (Pi.single i 1)
  let p : K[X] := ∑ i, monomial (e i) (a i)
  have hp : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    apply (hS.image (show Set.InjOn (fun u : Kˣ => (u : K)) S from
      fun _ _ _ _ hu => Units.ext hu)).mono
    rintro _ ⟨u, hu, rfl⟩
    change p.eval (u : K) = 0
    have hz : f (fun i => c i * (u : K) ^ e i) = 0 :=
      hker (Submodule.subset_span ⟨u, hu, rfl⟩)
    rw [pi_eq_sum_univ' (fun i => c i * (u : K) ^ e i), map_sum] at hz
    rw [← hz]
    simp only [p, eval_finsetSum, eval_monomial, a, map_smul, smul_eq_mul, mul_right_comm]
  have hzero (i : ι) : f (Pi.single i 1) = 0 := by
    have eq := congrArg (fun q : K[X] => q.coeff (e i)) hp
    simp only [p, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, he.eq_iff, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, coeff_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (hc i)
  apply hf
  apply LinearMap.ext
  intro x
  rw [pi_eq_sum_univ' x, map_sum]
  simp [hzero]

variable {s : ℕ} [NeZero s]

/-- Exponents after multiplication by the common factor `u^(i+j)`,
with the paper's one-based numbering of planes. -/
def edgeExponent (i j : Fin s) (k : Bool × Bool) : ℕ :=
  (if k.1 then 0 else 2 * (i.val + 1)) + (if k.2 then 2 * (j.val + 1) else 0)

def edgeSign (k : Bool × Bool) : K := if k.2 then -1 else 1

omit [NeZero s] in
theorem edgeExponent_injective {i j : Fin s} (h : i ≠ j) :
    Function.Injective (edgeExponent i j) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  have hn := mt Fin.ext h
  cases a <;> cases b <;> cases c <;> cases d <;> simp [edgeExponent] <;> omega

/-- A single off-diagonal block. -/
def block (i j : Fin s) (v : Bool × Bool → K) : Matrix (Idx s) (Idx s) K :=
  Matrix.of fun a b => if a.1 = i ∧ b.1 = j then v (a.2,b.2) else 0

omit [NeZero s] in
theorem block_add (i j : Fin s) (v w : Bool × Bool → K) :
    block i j (v + w) = block i j v + block i j w := by
  ext a b
  simp only [block, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split <;> simp

omit [NeZero s] in
theorem block_mul_zero {i j : Fin s} (h : i ≠ j) (v w : Bool × Bool → K) :
    block i j v * block i j w = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.1 = i
  · simp [block, hk, h]
  · simp [block, hk]

omit [NeZero s] in
theorem block_single (i j : Fin s) (a b : Bool) (t : K) :
    block i j (Pi.single (a,b) t) = Matrix.single (i,a) (j,b) t := by
  ext ⟨p,c⟩ ⟨q,d⟩
  simp only [block, Matrix.of_apply, Pi.single_apply, Prod.mk.injEq, Matrix.single]
  split_ifs <;> first | rfl | grind

theorem U_single_eq (i : Fin s) (t : K) :
    U (Pi.single i t) = 1 + block i (i + 1) (fun k => t * edgeSign k) := by
  ext ⟨p,a⟩ ⟨q,b⟩
  rw [U_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : p = i
  · subst p
    by_cases hq : q = i + 1
    · subst q
      cases b <;> simp [block, edgeSign]
    · simp [block, hq, Ne.symm hq]
  · simp [block, h]

omit [NeZero s] in
theorem twist_scalar (i j : Fin s) (a b : Bool) (u : Kˣ) (t : K) :
    twistEntry u (i,a) *
        (t * (u : K) ^ (i.val + 1 + (j.val + 1)) * edgeSign (a,b)) *
      twistEntry u⁻¹ (j,b) =
    t * (edgeSign (a,b) * (u : K) ^ edgeExponent i j (a,b)) := by
  have hu := u.ne_zero
  cases a <;> cases b <;>
    simp [twistEntry, edgeSign, edgeExponent, pow_add, two_mul] <;> field_simp

/-- After clearing denominators the twisted direction is a vector of
ordinary monomials in the unit parameter. -/
theorem twist_block (i : Fin s) (u : Kˣ) (t : K) :
    (twist u * unipotent (Pi.single i (t * (u : K) ^ (i.val + 1 + ((i + 1).val + 1)))) *
       (twist u)⁻¹).val =
    1 + block i (i + 1) (t • (fun k => edgeSign k * (u : K) ^ edgeExponent i (i+1) k)) := by
  have hi : (twist (s := s) u).val * ((twist u)⁻¹).val = 1 := by
    exact congrArg Subtype.val (mul_inv_cancel (twist u))
  change (twist u).val * U _ * ((twist u)⁻¹).val = _
  rw [U_single_eq, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hi, twist_inv]
  congr 1
  ext ⟨p,a⟩ ⟨q,b⟩
  unfold twist
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, block, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact twist_scalar _ _ _ _ _ _
  · simp

/-- The full block follows from infinitely many twisted lines on one edge. -/
theorem full_block_of_twisted_lines (G : Subgroup (SpecialLinearGroup (Idx s) K))
    (i : Fin s) (hij : i ≠ i + 1)
    (h : Set.Infinite {u : Kˣ | ∀ t : K,
      twist u * unipotent (Pi.single i t) * (twist u)⁻¹ ∈ G})
    (v : Bool × Bool → K) :
    ∃ g ∈ G, g.val = 1 + block i (i + 1) v := by
  let S := {u : Kˣ | ∀ t : K, twist u * unipotent (Pi.single i t) * (twist u)⁻¹ ∈ G}
  let W := (fun u : Kˣ => fun k => edgeSign k * (u : K) ^ edgeExponent i (i+1) k) '' S
  have hw : Submodule.span K W = ⊤ :=
    span_powers _ (edgeExponent_injective hij) edgeSign
      (by intro k; unfold edgeSign; split <;> simp) S h
  have hv : v ∈ Submodule.span K W := by rw [hw]; exact Submodule.mem_top
  suffices ∀ t : K, ∃ g ∈ G, g.val = 1 + block i (i+1) (t • v) by
    simpa only [one_smul] using this 1
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u, hu, rfl⟩ := hw
    intro t
    exact ⟨_, hu _, twist_block i u t⟩
  | zero =>
    intro t
    refine ⟨1, G.one_mem, ?_⟩
    change 1 = (_ : Matrix (Idx s) (Idx s) K)
    have hz : block i (i+1) (0 : Bool × Bool → K) = 0 := by
      ext a b
      simp [block]
    rw [smul_zero, hz, add_zero]
  | add v w _ _ hv hw =>
    intro t
    obtain ⟨a, ha, ea⟩ := hv t
    obtain ⟨b, hb, eb⟩ := hw t
    refine ⟨a * b, G.mul_mem ha hb, ?_⟩
    change a.val * b.val = _
    rw [ea, eb, smul_add, block_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_one, block_mul_zero hij, add_zero, add_assoc, add_comm (block _ _ (t • w))]
  | smul a _ _ ih =>
    intro t
    rw [smul_smul]
    exact ih _

/-- All special linear matrices are forced once each edge has a full line
for infinitely many twists. The set of twists may depend on the edge. -/
theorem eq_top_of_twists (G : Subgroup (SpecialLinearGroup (Idx s) K)) (hs : 2 ≤ s)
    (h : ∀ i : Fin s, Set.Infinite {u : Kˣ | ∀ t : K,
      twist u * unipotent (Pi.single i t) * (twist u)⁻¹ ∈ G}) : G = ⊤ := by
  apply eq_top_of_blocks
  intro i a b hne t
  have hij : i ≠ i + 1 := by
    intro hi
    have e : (0 : Fin s) = 1 := add_left_cancel (show i + 0 = i + 1 by simpa using hi)
    have hh := congrArg Fin.val e
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hs] at hh
    contradiction
  obtain ⟨g, hg, he⟩ := full_block_of_twisted_lines G i hij (h i) (Pi.single (a,b) t)
  rw [block_single] at he
  exact (show g = root (i,a) (i+1,b) hne t from Subtype.ext he) ▸ hg

end BinaryShift.Cycle
