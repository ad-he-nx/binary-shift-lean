module

public import BinaryShift.CircleFamily
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section


/-!
# Discrete spectrum in the all-circle example

We use the compact-orbit characterization of discrete spectrum for an
abelian measure-preserving action. Every complex L² observable must have
relatively compact orbit for the **whole family** of Koopman operators.
This is a norm-topology statement, with no restriction to continuous
observables. Pullback by a measurable factor map is an L² isometry, so it
suffices to prove compactness on the group of all intercepts and twists.
-/

open Filter MeasureTheory Set Topology

noncomputable section
namespace BinaryShift

section Spectrum

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

/-- Pure point spectrum in the equivalent almost-periodicity formulation
for abelian actions. Composition uses forward time. Since all group elements
are used, the orbit agrees with that for the inverse-time convention. -/
def DiscreteSpectrum (ν : Measure Y) (T : I → Y → Y) : Prop :=
  ∃ h : ∀ i, MeasurePreserving (T i) ν ν, ∀ f : Lp ℂ 2 ν,
    IsCompact (closure (range fun i => Lp.compMeasurePreserving (T i) (h i) f))

/-- The compact-orbit criterion is inherited by every subfamily of the action. -/
theorem DiscreteSpectrum.reindex {T : I → Y → Y} (h : DiscreteSpectrum ν T)
    {J : Type*} (p : J → I) : DiscreteSpectrum ν (fun j => T (p j)) := by
  obtain ⟨hm,hk⟩ := h
  refine ⟨fun j => hm (p j), fun f => (hk f).of_isClosed_subset isClosed_closure
    (closure_mono ?_)⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨p j,rfl⟩

private theorem intertwine_L2 {A : X → X} {T : Y → Y} {p : X → Y}
    (hp : MeasurePreserving p μ ν) (ha : MeasurePreserving A μ μ)
    (ht : MeasurePreserving T ν ν) (he : Function.Semiconj p A T) (f : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving p hp (Lp.compMeasurePreserving T ht f) =
      Lp.compMeasurePreserving A ha (Lp.compMeasurePreserving p hp f) := by
  apply Lp.ext
  have h₁ := (Lp.coeFn_compMeasurePreserving f ht).comp_tendsto
    hp.quasiMeasurePreserving.tendsto_ae
  have h₂ := (Lp.coeFn_compMeasurePreserving f hp).comp_tendsto
    ha.quasiMeasurePreserving.tendsto_ae
  refine (Lp.coeFn_compMeasurePreserving _ hp).trans (h₁.trans ?_)
  refine EventuallyEq.trans ?_ (h₂.symm.trans (Lp.coeFn_compMeasurePreserving _ ha).symm)
  exact Eventually.of_forall fun x => congrArg f (he x).symm

/-- An arbitrary measurable factor of a subfamily of a continuously
parametrized compact family of measure-preserving maps has compact L² orbits.
Continuity of the factor map is not needed. -/
theorem discreteSpectrum_of_compact_family [TopologicalSpace X] [R1Space X]
    [BorelSpace X] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (A : Z → X → X) (hc : Continuous (Function.uncurry A))
    (ha : ∀ z, MeasurePreserving (A z) μ μ)
    (T : I → Y → Y) (ht : ∀ i, MeasurePreserving (T i) ν ν)
    {p : X → Y} (hp : MeasurePreserving p μ ν)
    (a : I → Z) (he : ∀ i, Function.Semiconj p (A (a i)) (T i)) :
    DiscreteSpectrum ν T := by
  refine ⟨ht, fun f => ?_⟩
  let J := (Lp.compMeasurePreserving p hp : Lp ℂ 2 ν → Lp ℂ 2 μ)
  have hJ : Isometry J := Lp.isometry_compMeasurePreserving hp
  let K := range fun z => Lp.compMeasurePreserving (A z) (ha z) (J f)
  have hK : IsCompact K := by
    let B : C(Z, C(X,X)) := (⟨Function.uncurry A, hc⟩ : C(Z × X, X)).curry
    apply isCompact_range
    exact (continuous_const (y := J f)).compMeasurePreservingLp B.continuous
      (fun z => ha z) (by norm_num)
  have hc' : IsCompact (J ⁻¹' K) := hJ.isClosedEmbedding.isCompact_preimage hK
  refine hc'.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc'.isClosed)
  rintro _ ⟨i,rfl⟩
  exact ⟨a i, (intertwine_L2 hp (ha _) (ht _) (he i) f).symm⟩

end Spectrum

variable {s : ℕ}

namespace Spectrum

/-- All translations of the product of the compact twist group and all
circle intercepts. This family includes every weight vector at once. -/
def phaseTranslate (a x : rotations × (Fin s → Phase)) : rotations × (Fin s → Phase) :=
  (a.1 * x.1, a.2 + x.2)

theorem continuous_phaseTranslate :
    Continuous (Function.uncurry (phaseTranslate (s := s))) :=
  (continuous_fst.fst.mul continuous_snd.fst).prodMk
    (continuous_fst.snd.add continuous_snd.snd)

theorem measurePreserving_phaseTranslate (a : rotations × (Fin s → Phase)) :
    MeasurePreserving (phaseTranslate a) (phaseLaw s) (phaseLaw s) :=
  (measurePreserving_mul_left rotationLaw a.1).prod
    (measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (f := fun i x => a.2 i + x) (fun i => measurePreserving_add_left volume (a.2 i)))

variable [NeZero s]

/-- Code every circle, retaining the twist, then pass to the arithmetic
quotient by its compact parametrization. -/
def phaseFactor (θ : Fin s → Phase) (x : rotations × (Fin s → Phase)) : carrierSet s :=
  parametrization (x.1, fun i => circleCode (θ i) (x.2 i))

theorem measurePreserving_phaseFactor (θ : Fin s → Phase) :
    MeasurePreserving (phaseFactor θ) (phaseLaw s)
      (carrierLaw rotationLaw (fun i => circleLaw (θ i))) := by
  refine (measurePreserving_parametrization rotationLaw (fun i => circleLaw (θ i))).comp ?_
  exact (MeasurePreserving.id rotationLaw).prod
    (measurePreserving_pi (fun _ => volume) _ (f := fun i => circleCode (θ i))
      (fun i => (measurable_circleCode (θ i)).measurePreserving _))

def phaseStep (θ : Fin s → Phase) (w : Fin s → ℤ) : rotations × (Fin s → Phase) :=
  (rotor ^ (w 1), fun i => (w i - w (i + 1)) • θ i)

theorem phaseFactor_equivariant (θ : Fin s → Phase) (w : Fin s → ℤ) :
    Function.Semiconj (phaseFactor θ) (phaseTranslate (phaseStep θ w)) (onCarrier w) := by
  intro x
  simp only [phaseFactor, onCarrier, Homeomorph.symm_apply_apply]
  apply congrArg parametrization
  apply Prod.ext
  · rfl
  · funext i
    exact circleCode_add _ _ _

end Spectrum

open Spectrum

/-- All integer weight translations on the compact carrier have jointly
precompact L² orbits when every sequence is a circle code. No independence
of the angles is needed for this spectral assertion. -/
theorem all_circle_discreteSpectrum [NeZero s] (θ : Fin s → Phase) :
    DiscreteSpectrum (carrierLaw rotationLaw (fun i => circleLaw (θ i))) onCarrier := by
  have : (phaseLaw s).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact discreteSpectrum_of_compact_family phaseTranslate continuous_phaseTranslate
    measurePreserving_phaseTranslate onCarrier
    (measurePreserving_onCarrier rotationLaw _ (fun i => circleLaw_stationary (θ i) 1))
    (measurePreserving_phaseFactor θ) (phaseStep θ) (phaseFactor_equivariant θ)

/-- The actual rank-`r+2` action in the circle-family realization of
Theorem 2, with a circle rotation also in the first position. -/
theorem circleFamily_discreteSpectrum (r : ℕ) (θ : Phase) :
    DiscreteSpectrum (carrierLaw rotationLaw (circleFamily r (circleLaw θ)))
      (fun a : Parameters r => onCarrier (weights a)) := by
  let angles := Fin.cons (α := fun _ => Phase) θ (circleAngles r)
  have he : circleFamily r (circleLaw θ) = fun i => circleLaw (angles i) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [angles]
    | succ i => simp [angles]
  rw [he]
  exact (all_circle_discreteSpectrum angles).reindex weights

end BinaryShift
