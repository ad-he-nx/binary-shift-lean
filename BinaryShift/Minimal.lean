module

public import BinaryShift.Torus
public import BinaryShift.Intercept

@[expose] public section


/-!
The minimal example of §2. Every block is a semicircle coding. The support
is exactly the image of the product of the twist group and all coding
closures. A continuous equivariant map remembers every intercept. Its fibres
are singletons off the null set of boundary visits.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set Topology Filter Spectrum

variable {s : ℕ} [NeZero s]

/-- Every coded block lies in its own circle subshift, without any further
constraint on the joint point. -/
def jointSupport (θ : Fin s → Phase) : Set (carrierSet s) :=
  {x | ∀ i, (parametrization.symm x).2 i ∈ circleShift (θ i)}

private theorem mem_support_of_preserving {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) (hc : Continuous f) {x : X} (hx : x ∈ μ.support) :
    f x ∈ ν.support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hu ho
  rw [← hf.measure_preimage ho.measurableSet.nullMeasurableSet]
  exact (Measure.mem_support_iff_forall _).mp hx _ (hc.continuousAt (ho.mem_nhds hu))

omit [NeZero s] in
private theorem pi_support (θ : Fin s → Phase) (e : Fin s → Bits)
    (he : ∀ i, e i ∈ circleShift (θ i)) :
    e ∈ (Measure.pi (fun i => circleLaw (θ i))).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hu
  rw [nhds_pi, Filter.mem_pi] at hu
  obtain ⟨I,_,V,hV,hsub⟩ := hu
  have hp (i : Fin s) : 0 < circleLaw (θ i) (V i) := by
    have hi : e i ∈ (circleLaw (θ i)).support := by rw [circleLaw_support]; exact he i
    exact (Measure.mem_support_iff_forall _).mp hi _ (hV i)
  refine lt_of_lt_of_le ?_ (measure_mono (s := univ.pi V)
    (fun z hz => hsub (fun i _ => hz i (mem_univ i))))
  rw [Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i).ne'))

theorem carrierLaw_support (θ : Fin s → Phase) :
    (carrierLaw rotationLaw (fun i => circleLaw (θ i))).support = jointSupport θ := by
  let η := fun i => circleLaw (θ i)
  refine Subset.antisymm ?_ ?_
  · intro x hx i
    have hp := (measurePreserving_modelCoordinate rotationLaw η i).comp
      (measurePreserving_parametrization_symm rotationLaw η)
    rw [← circleLaw_support]
    exact mem_support_of_preserving hp
      ((continuous_apply i).comp parametrization.symm.continuous.snd) hx
  · intro x hx
    let p : Model s := parametrization.symm x
    have hp : p ∈ (rotationLaw.prod (Measure.pi η)).support := by
      rw [Measure.mem_support_iff_forall]
      intro U hu
      obtain ⟨V,W,hV,hv,hW,hw,hsub⟩ := mem_nhds_prod_iff'.mp hu
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hV.measure_pos rotationLaw ⟨_,hv⟩).ne'
        ((Measure.mem_support_iff_forall _).mp (pi_support θ p.2 hx) _ (hW.mem_nhds hw)).ne'
    have h := mem_support_of_preserving (measurePreserving_parametrization rotationLaw η)
      parametrization.continuous hp
    simpa only [p, Homeomorph.apply_symm_apply] using h

/-- The factor keeps the compact twist and recovers the intercepts. -/
def jointIntercept (θ : Fin s → Phase) (x : carrierSet s) : Torus s :=
  (Additive.ofMul (parametrization.symm x).1,
    fun i => intercept (θ i) ((parametrization.symm x).2 i))

theorem measurable_jointIntercept (θ : Fin s → Phase)
    (hd : ∀ i, DenseRange (fun k : ℕ => k • θ i)) : Measurable (jointIntercept θ) := by
  refine Measurable.prodMk parametrization.symm.continuous.fst.measurable ?_
  exact Measurable.of_eval fun i => (measurable_intercept _ (hd i)).comp
    ((measurable_pi_apply i).comp parametrization.symm.continuous.snd.measurable)

theorem continuousOn_jointIntercept (θ : Fin s → Phase)
    (hd : ∀ i, DenseRange (fun k : ℕ => k • θ i)) :
    ContinuousOn (jointIntercept θ) (jointSupport θ) := by
  refine ContinuousOn.prodMk parametrization.symm.continuous.fst.continuousOn ?_
  exact continuousOn_pi.mpr fun i => (continuousOn_intercept _ (hd i)).comp
    ((continuous_apply i).comp parametrization.symm.continuous.snd).continuousOn
    (fun _ hx => hx i)

theorem jointIntercept_equivariant (θ : Fin s → Phase)
    (hd : ∀ i, DenseRange (fun k : ℕ => k • θ i)) (w : Fin s → ℤ)
    (x : carrierSet s) (hx : x ∈ jointSupport θ) :
    jointIntercept θ (onCarrier w x) = torusShift θ w + jointIntercept θ x := by
  simp only [jointIntercept, onCarrier, Homeomorph.symm_apply_apply]
  refine Prod.ext rfl ?_
  funext i
  exact intercept_shift _ (hd i) (hx i) _

theorem onCarrier_jointSupport (θ : Fin s → Phase) (w : Fin s → ℤ) :
    MapsTo (onCarrier w) (jointSupport θ) (jointSupport θ) := by
  intro x hx i
  simp only [onCarrier, Homeomorph.symm_apply_apply]
  exact shift_mem_circleShift _ (hx i) _

theorem jointIntercept_surjOn (θ : Fin s → Phase)
    (hd : ∀ i, DenseRange (fun k : ℕ => k • θ i)) :
    SurjOn (jointIntercept θ) (jointSupport θ) univ := by
  intro g _
  refine ⟨phaseFactor θ g, ?_, ?_⟩
  · intro i
    simp only [phaseFactor, Homeomorph.symm_apply_apply]
    exact circleCode_mem _ _
  · simp only [phaseFactor, jointIntercept, Homeomorph.symm_apply_apply]
    exact Prod.ext rfl (funext fun i => intercept_circleCode _ (hd i) _)

omit [NeZero s] in
theorem torus_regular_ae (θ : Fin s → Phase) :
    ∀ᵐ g ∂torusLaw s, ∀ i, g.2 i ∉ boundarySet (θ i) := by
  refine ae_all_iff.mpr (fun i => ?_)
  have hp : MeasurePreserving (fun g : Torus s => g.2 i) (torusLaw s) volume :=
    (measurePreserving_eval (fun _ : Fin s => (volume : Measure Phase)) i).comp
      (measurePreserving_snd (μ := rotationLaw))
  have hz : ∀ᵐ x ∂(volume : Measure Phase), x ∉ boundarySet (θ i) := by
    rw [ae_iff]
    simpa using (boundarySet_countable _).measure_zero volume
  rw [← hp.map_eq] at hz
  exact ae_of_ae_map hp.measurable.aemeasurable hz

/-- At every regular phase the whole fibre is the singleton supplied by
the half-open coding, even among limits of other itineraries. -/
theorem jointIntercept_singleton_ae (θ : Fin s → Phase) :
    ∀ᵐ g ∂torusLaw s, ∀ x ∈ jointSupport θ, jointIntercept θ x = g → phaseFactor θ g = x := by
  filter_upwards [torus_regular_ae θ] with g hg
  rintro x hx rfl
  apply parametrization.symm.injective
  simp only [phaseFactor, Homeomorph.symm_apply_apply]
  refine Prod.ext rfl ?_
  funext i
  exact circleCode_intercept _ (hx i) (hg i)

theorem strictLaw_of_circle_steps {A : Type} (θ : Fin s → Phase)
    (hd : ∀ i, DenseRange (fun k : ℕ => k • θ i))
    (W : A → Fin s → ℤ) (hW : DenseRange (fun a => torusShift θ (W a))) :
    StrictLaw (fun a => onCarrier (W a))
      (carrierLaw rotationLaw (fun i => circleLaw (θ i))) := by
  letI : CompactSpace (carrierSet s) := parametrization.compactSpace
  have hp : MeasurePreserving (fun g : Torus s => phaseFactor θ g) (torusLaw s)
      (carrierLaw rotationLaw (fun i => circleLaw (θ i))) := measurePreserving_phaseFactor θ
  refine strictLaw_of_translation hW hp (measurable_jointIntercept θ hd) ?_ ?_ ?_ ?_ ?_
  · rw [carrierLaw_support]
    exact continuousOn_jointIntercept θ hd
  · rw [carrierLaw_support]
    exact jointIntercept_singleton_ae θ
  · exact fun a => measurePreserving_onCarrier rotationLaw _
      (fun i => circleLaw_stationary (θ i) 1) (W a)
  · rw [carrierLaw_support]
    exact fun a => onCarrier_jointSupport θ _
  · rw [carrierLaw_support]
    exact fun a => jointIntercept_equivariant θ hd _

theorem circleFamily_support (r : ℕ) (θ : Phase) :
    (carrierLaw rotationLaw (circleFamily r (circleLaw θ))).support =
      jointSupport (jointAngles r θ) := by
  rw [← jointAngles_family, carrierLaw_support]

/-- Every first angle with dense forward orbit gives the minimal example.
The family used for the auxiliary coordinates is unchanged. -/
theorem circle_strict (r : ℕ) {θ : Phase} (hd : DenseRange (fun k : ℕ => k • θ)) :
    StrictLaw (fun a : Parameters r => onCarrier (weights a))
      (carrierLaw rotationLaw (circleFamily r (circleLaw θ))) := by
  rw [← jointAngles_family]
  exact strictLaw_of_circle_steps _ (jointAngles_forward r hd) weights (jointAngles_dense r hd)

end BinaryShift
