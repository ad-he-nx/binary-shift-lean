module

public import BinaryShift.Near
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.MetricSpace.Ultra.Pi

@[expose] public section


/-!
# Smooth cutoffs on the two-place quotient

On a neighbourhood of **each** representative the observable must agree
with a smooth function of the real matrix entries alone. A change of lift
is right multiplication by a fixed arithmetic matrix, polynomial in the
real entries. Small closed balls of finite entries are compact and open.
-/

open Filter Topology Set
open scoped ContDiff

noncomputable section
namespace BinaryShift
open Cycle

abbrev RealEntries (s : ℕ) := Idx s → Idx s → ℝ
abbrev FiniteEntries (s : ℕ) := Idx s → Idx s → ℚ_[3]

variable {s : ℕ}

def realEntries (a : Ambient (Idx s)) : RealEntries s := fun i j => (a i j).1

def finiteEntries (a : Ambient (Idx s)) : FiniteEntries s := fun i j => (a i j).2

@[fun_prop] theorem continuous_realEntries : Continuous (realEntries (s := s)) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_entry i j).fst

@[fun_prop] theorem continuous_finiteEntries : Continuous (finiteEntries (s := s)) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_entry i j).snd

/-- Smooth in real matrix entries and locally constant in finite-place entries. -/
def SmoothObservable (F : Space (Idx s) → ℝ) : Prop :=
  ∀ a : Ambient (Idx s), ∃ f : RealEntries s → ℝ, ContDiff ℝ ∞ f ∧
    ∀ᶠ g in 𝓝 a, F (QuotientGroup.mk g) = f (realEntries g)

theorem SmoothObservable.continuous {F : Space (Idx s) → ℝ}
    (h : SmoothObservable F) : Continuous F := by
  have hq : IsQuotientMap (QuotientGroup.mk : Ambient (Idx s) → Space (Idx s)) :=
    QuotientGroup.isOpenQuotientMap_mk.isQuotientMap
  rw [hq.continuous_iff, continuous_iff_continuousAt]
  intro a
  obtain ⟨f, hf, he⟩ := h a
  exact (hf.continuous.comp continuous_realEntries).continuousAt.congr
    (he.mono fun _ eq => eq.symm)

private def splitEntries (s : ℕ) :
    Matrix (Idx s) (Idx s) Places ≃ₜ RealEntries s × FiniteEntries s where
  toFun g := (fun i j => (g i j).1, fun i j => (g i j).2)
  invFun x := Matrix.of fun i j => (x.1 i j, x.2 i j)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_ <;> apply continuous_pi <;> intro i <;>
      apply continuous_pi <;> intro j
    · exact ((continuous_apply j).comp (continuous_apply i)).fst
    · exact ((continuous_apply j).comp (continuous_apply i)).snd
  continuous_invFun := by
    apply continuous_matrix
    intro i j
    change Continuous (fun x : RealEntries s × FiniteEntries s => (x.1 i j, x.2 i j))
    fun_prop

private theorem entries_closedEmbedding :
    IsClosedEmbedding (fun a : Ambient (Idx s) => (realEntries a, finiteEntries a)) := by
  have h : IsClosed {g : Matrix (Idx s) (Idx s) Places | g.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  exact (splitEntries s).isClosedEmbedding.comp h.isClosedEmbedding_subtypeVal

/-- Real matrix multiplication by a fixed arithmetic element is smooth on
all real matrices, including matrices off the determinant-one locus. -/
private def rightTranslate (d : Ambient (Idx s)) (x : RealEntries s) : RealEntries s :=
  fun i j => ∑ k, x i k * realEntries d k j

private theorem rightTranslate_entries (d g : Ambient (Idx s)) :
    realEntries (g * d) = rightTranslate d (realEntries g) := by
  funext i j
  change realMap (g * d) i j = _
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  rfl

private theorem rightTranslate_smooth (d : Ambient (Idx s)) :
    ContDiff ℝ ∞ (rightTranslate d) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  unfold rightTranslate
  refine ContDiff.sum (f := fun k (x : RealEntries s) => x i k * realEntries d k j)
    (fun k _ => ?_)
  exact (contDiff_apply_apply ℝ i k).mul contDiff_const

/-- A patch of matrices projecting injectively around the given lift. -/
private theorem injective_patch (a : Ambient (Idx s))
    {V : Set (Space (Idx s))} (hv : V ∈ 𝓝 (QuotientGroup.mk a)) :
    ∃ U : Set (Ambient (Idx s)), IsOpen U ∧ a ∈ U ∧ U ⊆ QuotientGroup.mk ⁻¹' V ∧
      InjOn (QuotientGroup.mk : Ambient (Idx s) → Space (Idx s)) U := by
  let D := {g : Ambient (Idx s) | g ∈ lattice (Idx s) ∧ g ≠ 1}
  have hD : Dᶜ ∈ 𝓝 (a⁻¹ * a) := (closed_nonidentity_lattice s).isOpen_compl.mem_nhds
    (by simp)
  have hc : Continuous (fun p : Ambient (Idx s) × Ambient (Idx s) => p.1⁻¹ * p.2) :=
    continuous_fst.inv.mul continuous_snd
  obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp
    (hc.continuousAt.preimage_mem_nhds (x := (a,a)) hD)
  obtain ⟨U,hU,ho,ha⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hS hT) (QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hv))
  refine ⟨U,ho,ha,fun x hx => (hU hx).2,?_⟩
  intro x hx y hy he
  apply inv_mul_eq_one.mp
  by_contra hn
  exact hST (a := (x,y)) ⟨(hU hx).1.1,(hU hy).1.2⟩ ⟨coset_eq.mp he, hn⟩

/-- Extend a function on an injective patch by zero on the quotient.
Compact support *inside* the patch ensures smoothness along its frontier. -/
private theorem descend_bump {U K : Set (Ambient (Idx s))} (ho : IsOpen U)
    (hi : InjOn (QuotientGroup.mk : Ambient (Idx s) → Space (Idx s)) U)
    (hK : IsCompact K) (hKU : K ⊆ U) (b : Ambient (Idx s) → ℝ)
    (hzero : ∀ a ∉ K, b a = 0)
    (hs : ∀ a, ∃ f : RealEntries s → ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ g in 𝓝 a, b g = f (realEntries g)) :
    ∃ F : Space (Idx s) → ℝ, SmoothObservable F ∧ HasCompactSupport F ∧
      (∀ a ∈ U, F (QuotientGroup.mk a) = b a) ∧
      ∀ x ∉ (QuotientGroup.mk '' K), F x = 0 := by
  classical
  let q : Ambient (Idx s) → Space (Idx s) := QuotientGroup.mk
  let F : Space (Idx s) → ℝ := fun x => if h : x ∈ q '' U then b h.choose else 0
  have he (g) (hg : g ∈ U) : F (q g) = b g := by
    have h : q g ∈ q '' U := ⟨g, hg, rfl⟩
    unfold F
    rw [dif_pos h]
    exact congrArg b (hi h.choose_spec.1 hg h.choose_spec.2)
  have hz (x) (hx : x ∉ q '' K) : F x = 0 := by
    unfold F
    split
    · rename_i h
      exact hzero _ (fun hk => hx ⟨_, hk, h.choose_spec.2⟩)
    · rfl
  have hc : Continuous q := QuotientGroup.continuous_mk
  refine ⟨F, ?_, HasCompactSupport.intro (hK.image hc) hz, he, hz⟩
  intro a
  by_cases ha : q a ∈ q '' K
  · obtain ⟨y, hy, heq⟩ := ha
    let d := a⁻¹ * y
    have hd : d ∈ lattice (Idx s) := coset_eq.mp heq.symm
    have ht : Tendsto (fun g => g * d) (𝓝 a) (𝓝 y) := by
      have hmul : Continuous (fun g : Ambient (Idx s) => g * d) :=
        continuous_id.mul continuous_const
      simpa only [d, mul_inv_cancel_left] using hmul.tendsto a
    obtain ⟨f, hf, hlocal⟩ := hs y
    refine ⟨f ∘ rightTranslate d, hf.comp (rightTranslate_smooth d), ?_⟩
    filter_upwards [ht.eventually (ho.eventually_mem (hKU hy)), ht.eventually hlocal]
      with g hg hg'
    have hq := he (g * d) hg
    change F (QuotientGroup.mk (g * d)) = _ at hq
    rw [QuotientGroup.mk_mul_of_mem _ hd] at hq
    rw [hq, hg', rightTranslate_entries]
    rfl
  · refine ⟨fun _ => 0, contDiff_const, ?_⟩
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      ((hK.image hc).isClosed.isOpen_compl.mem_nhds ha)] with g hg
    exact hz _ hg

/-- A compactly supported smooth bump equal to one near any point of an
open set, with support inside that set. -/
theorem exists_smooth_bump (x : Space (Idx s)) {V : Set (Space (Idx s))} (hv : V ∈ 𝓝 x) :
    ∃ F : Space (Idx s) → ℝ, SmoothObservable F ∧ HasCompactSupport F ∧
      (∀ y ∉ V, F y = 0) ∧ ∀ᶠ y in 𝓝 x, F y = 1 := by
  classical
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨U, ho, ha, huv, hi⟩ := injective_patch a hv
  obtain ⟨W, hw, he⟩ := entries_closedEmbedding.isInducing.isOpen_iff.mp ho
  have hw' : (realEntries a, finiteEntries a) ∈ W := by rw [← he] at ha; exact ha
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp (hw.mem_nhds hw')
  obtain ⟨r, hr, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  obtain ⟨d, hd, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  let Q := Metric.closedBall (finiteEntries a) d
  let K := (fun g : Ambient (Idx s) => (realEntries g, finiteEntries g)) ⁻¹'
    (Metric.closedBall (realEntries a) r ×ˢ Q)
  have hc : IsCompact K := entries_closedEmbedding.isCompact_preimage
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hku : K ⊆ U := by
    rw [← he]
    exact preimage_mono ((prod_mono hR hD).trans hST)
  let c : ContDiffBump (realEntries a) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let b : Ambient (Idx s) → ℝ :=
    fun g => if finiteEntries g ∈ Q then c (realEntries g) else 0
  have hq : IsClopen Q := IsUltrametricDist.isClopen_closedBall _ hd.ne'
  have hb (g) (hg : g ∉ K) : b g = 0 := by
    unfold b
    split
    · rename_i h
      exact c.zero_of_le_dist (le_of_not_gt fun hlt => hg ⟨hlt.le, h⟩)
    · rfl
  have hs (g : Ambient (Idx s)) : ∃ f : RealEntries s → ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ h in 𝓝 g, b h = f (realEntries h) := by
    by_cases h : finiteEntries g ∈ Q
    · refine ⟨c, c.contDiff, ?_⟩
      filter_upwards [continuous_finiteEntries.continuousAt.preimage_mem_nhds
        (hq.isOpen.mem_nhds h)] with y hy
      exact if_pos hy
    · refine ⟨fun _ => 0, contDiff_const, ?_⟩
      filter_upwards [continuous_finiteEntries.continuousAt.preimage_mem_nhds
        (hq.isClosed.isOpen_compl.mem_nhds h)] with y hy
      exact if_neg hy
  obtain ⟨F, hF, hk, hloc, hz⟩ := descend_bump ho hi hc hku b hb hs
  refine ⟨F,hF,hk,?_,?_⟩
  · intro y hy
    apply hz
    rintro ⟨g, hg, rfl⟩
    exact hy (huv (hku hg))
  · have hh : ∀ᶠ g in 𝓝 a, F (QuotientGroup.mk g) = 1 := by
      filter_upwards [ho.mem_nhds ha, continuous_finiteEntries.continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds _ hd),
        (continuous_realEntries.tendsto a).eventually c.eventuallyEq_one] with g hg hg' hg''
      rw [hloc g hg, show b g = c (realEntries g) from if_pos hg']
      exact hg''
    rw [← QuotientGroup.isOpenQuotientMap_mk.map_nhds_eq a]
    exact hh

end BinaryShift
