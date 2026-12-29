module

public import BinaryShift.Minimal
public import BinaryShift.Conclusion
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section


/-!
# Pure point spectrum in the minimal example

For the common circle example the continuous intercept map on the support
is the measurable inverse of the coding, up to null sets. Continuous
characters of the compact group of intercepts and twists separate points.
For twists we use finite quotients by open subgroups and finite abelian
duality. Stone–Weierstrass and density of continuous functions in L² give
the dense span of simultaneous eigenvectors after composition with the
intercept map.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set Topology Filter Spectrum Submodule

/-- The complex linear span of all simultaneous Koopman eigenvectors is
dense in L², with eigenvalues of modulus one. -/
def PurePointSpectrum {Y A : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (T : A → Y → Y) : Prop :=
  ∃ h : ∀ a, MeasurePreserving (T a) μ μ,
    (span ℂ {f : Lp ℂ 2 μ | f ≠ 0 ∧ ∀ a, ∃ z : ℂ, ‖z‖ = 1 ∧
      Lp.compMeasurePreserving (T a) (h a) f = z • f}).topologicalClosure = ⊤

namespace Spectrum

variable {s : ℕ}

/-- The characters of all circle and twist coordinates taken together. -/
private def characters (s : ℕ) : Set C(Torus s, ℂ) :=
  {χ | (∀ x, ‖χ x‖ = 1) ∧ ∀ x y, χ (x + y) = χ x * χ y}

private theorem separate_twists {x y : Torus s} (h : x.1 ≠ y.1) :
    ∃ χ ∈ characters s, χ x ≠ χ y := by
  let v : Additive rotations → ℤ_[3] := fun u => u.toMul.val.val
  have hc : Continuous v :=
    (show Continuous (fun u : rotations => u.val.val) from
      Units.continuous_val.comp continuous_subtypeVal)
  have hi : Function.Injective v := fun _ _ he =>
    Additive.toMul.injective (Subtype.ext (Units.ext he))
  let d := dist (v (-x.1 + y.1)) (v 0)
  have hd : 0 < d := dist_pos.mpr (hi.ne (mt neg_add_eq_zero.mp h))
  have ho := (IsUltrametricDist.isClopen_ball (v 0) d).preimage hc
  obtain ⟨H,hH⟩ := IsTopologicalAddGroup.exist_openAddSubgroup_sub_clopen_nhds_of_zero ho
    (Metric.mem_ball_self hd)
  let Q := Additive rotations ⧸ H.toAddSubgroup
  have hq : (x.1 : Q) ≠ (y.1 : Q) := fun he =>
    lt_irrefl d (Metric.mem_ball.mp (hH (QuotientAddGroup.eq.mp he)))
  obtain ⟨ψ,hψ⟩ : ∃ ψ : AddChar Q ℂ, ψ x.1 ≠ ψ y.1 := by
    by_contra! hχ
    apply hq
    apply AddChar.doubleDualEmb_injective
    ext χ
    exact hχ χ
  let χ : C(Torus s, ℂ) := ⟨fun z => ψ z.1,
    (continuous_of_discreteTopology (f := ψ)).comp
      (QuotientAddGroup.continuous_mk.comp continuous_fst)⟩
  refine ⟨χ, ⟨fun z => ψ.norm_apply (z.1 : Q), ?_⟩, hψ⟩
  intro u w
  exact ψ.map_add_eq_mul (u.1 : Q) (w.1 : Q)

private theorem characters_separate {x y : Torus s} (h : x ≠ y) :
    ∃ χ ∈ characters s, χ x ≠ χ y := by
  by_cases h₁ : x.1 = y.1
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (fun h₂ => h (Prod.ext h₁ h₂) : x.2 ≠ y.2)
    let χ : C(Torus s, ℂ) := ⟨fun z => (AddCircle.toCircle (z.2 i) : ℂ),
      continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp
        ((continuous_apply i).comp continuous_snd))⟩
    refine ⟨χ, ⟨fun _ => Circle.norm_coe _, ?_⟩, ?_⟩
    · intro u w
      exact congrArg (fun z : Circle => (z : ℂ)) (AddCircle.toCircle_add (u.2 i) (w.2 i))
    · exact fun he => hi (AddCircle.injective_toCircle one_ne_zero (Subtype.ext he))
  · exact separate_twists h₁

private def characterAlgebra (s : ℕ) : StarSubalgebra ℂ C(Torus s, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (characters s)
  star_mem' := by
    change Algebra.adjoin ℂ (characters s) ≤ star (Algebra.adjoin ℂ (characters s))
    apply Algebra.adjoin_le
    rintro χ ⟨hn,ha⟩
    apply Algebra.subset_adjoin
    change star χ ∈ characters s
    exact ⟨fun x => by simp [hn], fun x y => by simp [ha]⟩

private theorem characters_dense (s : ℕ) :
    (span ℂ (characters s)).topologicalClosure = ⊤ := by
  have hs : (characterAlgebra s).SeparatesPoints := by
    intro x y he
    obtain ⟨χ,hχ,hn⟩ := characters_separate he
    exact ⟨_, ⟨χ, Algebra.subset_adjoin hχ, rfl⟩, hn⟩
  have ha : (characterAlgebra s).toSubalgebra.toSubmodule = span ℂ (characters s) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Subset.trans ?_ Submodule.subset_span
    intro χ hχ
    refine Submonoid.closure_induction (fun _ => id) ?_ ?_ hχ
    · exact ⟨fun _ => by simp, fun _ _ => by simp⟩
    · rintro f g _ _ ⟨hf,ha⟩ ⟨hg,hb⟩
      exact ⟨fun x => by simp [hf, hg],
        fun x y => by simp only [ContinuousMap.mul_apply, ha, hb]; ring⟩
  rw [← ha]
  exact congrArg (fun A : StarSubalgebra ℂ C(Torus s, ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs)

variable [NeZero s] (θ : Fin s → Phase)
    (hd : ∀ i, DenseRange (fun k : ℕ => k • θ i))

include hd

/-- The intercept map recovers every coded point, including codes with a
visit to a boundary of a semicircle. -/
theorem jointIntercept_phaseFactor (g : Torus s) :
    jointIntercept θ (phaseFactor θ g) = g := by
  simp only [phaseFactor, jointIntercept, Homeomorph.symm_apply_apply]
  exact Prod.ext rfl (funext fun i => intercept_circleCode _ (hd i) _)

theorem measurePreserving_jointIntercept :
    MeasurePreserving (jointIntercept θ) (carrierLaw rotationLaw (fun i => circleLaw (θ i)))
      (torusLaw s) := by
  have hp : MeasurePreserving (fun g : Torus s => phaseFactor θ g) (torusLaw s)
      (carrierLaw rotationLaw (fun i => circleLaw (θ i))) := measurePreserving_phaseFactor θ
  refine ⟨measurable_jointIntercept θ hd, ?_⟩
  rw [← hp.map_eq, Measure.map_map (measurable_jointIntercept θ hd) hp.measurable,
    show (jointIntercept θ ∘ fun g : Torus s => phaseFactor θ g) = id from
      funext (jointIntercept_phaseFactor θ hd), Measure.map_id]

/-- In the other direction the inverse identity holds almost everywhere. -/
theorem phaseFactor_jointIntercept_ae :
    ∀ᵐ x ∂carrierLaw rotationLaw (fun i => circleLaw (θ i)),
      phaseFactor θ (jointIntercept θ x) = x := by
  have hs : ∀ᵐ x ∂carrierLaw rotationLaw (fun i => circleLaw (θ i)), x ∈ jointSupport θ := by
    rw [← carrierLaw_support]
    exact Measure.support_mem_ae
  filter_upwards [hs, (measurePreserving_jointIntercept θ hd).quasiMeasurePreserving.ae
    (jointIntercept_singleton_ae θ)] with x hx h
  exact h x hx rfl

omit [NeZero s] hd in
private theorem pullback_surjective {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {p : A → B} {q : B → A}
    (hp : MeasurePreserving p μ ν) (hq : MeasurePreserving q ν μ)
    (he : ∀ᵐ x ∂μ, q (p x) = x) :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ ℂ p hp : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ) := by
  intro f
  refine ⟨Lp.compMeasurePreserving q hq f, ?_⟩
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hp).trans ?_
  refine ((Lp.coeFn_compMeasurePreserving f hq).comp_tendsto
    hp.quasiMeasurePreserving.tendsto_ae).trans ?_
  filter_upwards [he] with x hx
  exact congrArg f hx

/-- Simultaneous eigenvectors for arbitrary families of weights.
The eigenvalue at a weight is the value of the corresponding compact
group character on that translation. -/
theorem purePoint_of_circle_steps {A : Type*} (W : A → Fin s → ℤ) :
    PurePointSpectrum (carrierLaw rotationLaw (fun i => circleLaw (θ i)))
      (fun a => onCarrier (W a)) := by
  let μ := carrierLaw rotationLaw (fun i => circleLaw (θ i))
  have hs : ∀ᵐ x ∂μ, x ∈ jointSupport θ := by
    rw [← carrierLaw_support]
    exact Measure.support_mem_ae
  have hp := measurePreserving_jointIntercept θ hd
  have hq : MeasurePreserving (fun g : Torus s => phaseFactor θ g) (torusLaw s) μ :=
    measurePreserving_phaseFactor θ
  let J : Lp ℂ 2 (torusLaw s) →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ (jointIntercept θ) hp
  have hJ : Function.Surjective J :=
    pullback_surjective hp hq (phaseFactor_jointIntercept_ae θ hd)
  let L : C(Torus s, ℂ) →L[ℂ] Lp ℂ 2 (torusLaw s) := ContinuousMap.toLp 2 (torusLaw s) ℂ
  let P := J.toContinuousLinearMap.comp L
  have hL : DenseRange L := ContinuousMap.toLp_denseRange ℂ (torusLaw s) ℂ (by norm_num)
  have hP : DenseRange P := hJ.denseRange.comp hL J.continuous
  have hdense := hP.topologicalClosure_map_submodule (characters_dense s)
  rw [Submodule.map_span] at hdense
  have hT (a : A) : MeasurePreserving (onCarrier (W a)) μ μ :=
    measurePreserving_onCarrier rotationLaw _ (fun i => circleLaw_stationary (θ i) 1) _
  refine ⟨hT, top_unique ?_⟩
  rw [← hdense]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨χ, ⟨hn,ha⟩, rfl⟩
  constructor
  · have hχ : χ ≠ 0 := by
      intro hz
      have hh := hn 0
      simp [hz] at hh
    have hl : Function.Injective L := ContinuousMap.toLp_injective (torusLaw s)
    intro hz
    apply hχ
    apply hl
    apply J.injective
    rw [map_zero, map_zero]
    exact hz
  · intro a
    let t := torusShift θ (W a)
    refine ⟨χ t, hn t, ?_⟩
    have he : ⇑(P χ) =ᵐ[μ] χ ∘ (jointIntercept θ) :=
      (Lp.coeFn_compMeasurePreserving (L χ) hp).trans
        ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (torusLaw s) χ).comp_tendsto
          hp.quasiMeasurePreserving.tendsto_ae)
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving (P χ) (hT a)).trans ?_
    refine (he.comp_tendsto (hT a).quasiMeasurePreserving.tendsto_ae).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul (χ t) (P χ)).symm
    filter_upwards [hs, he] with x hx hx'
    change χ (jointIntercept θ (onCarrier (W a) x)) = χ t * P χ x
    rw [jointIntercept_equivariant θ hd _ _ hx, ha, hx']
    rfl

end Spectrum

/-- The probability in the minimal example of Theorem 2 has pure point
spectrum in the dense complex span formulation for the full group. -/
theorem circle_purePoint (r : ℕ) {θ : Phase} (hd : DenseRange (fun k : ℕ => k • θ)) :
    PurePointSpectrum (realization r (circleLaw θ)) translate := by
  rw [realization, ← jointAngles_family]
  exact purePoint_of_circle_steps _ (jointAngles_forward r hd) weights

end BinaryShift
