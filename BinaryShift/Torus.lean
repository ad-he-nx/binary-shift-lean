module

public import BinaryShift.Spectrum
public import BinaryShift.Strict

@[expose] public section


/-!
The compact group of all intercepts and the twist. The second generator is
dense in the subgroup fixing the first intercept. The first generator has
dense projection to that intercept. No independence involving the first
angle is required.
-/

noncomputable section
namespace BinaryShift
open MeasureTheory Set Topology Filter Spectrum

scoped instance : MeasurableSpace (Additive rotations) := rotationsMeasurableSpace
scoped instance : BorelSpace (Additive rotations) := ⟨rfl⟩
scoped instance : SecondCountableTopology (Additive rotations) := secondCountable_rotations
scoped instance : T2Space (Additive rotations) := inferInstanceAs (T2Space rotations)

abbrev Torus (n : ℕ) := Additive rotations × (Fin n → Phase)

def torusLaw (n : ℕ) : Measure (Torus n) := phaseLaw n

instance torusLaw_probability (n : ℕ) : IsProbabilityMeasure (torusLaw n) :=
  phaseLaw_probability n

instance torusLaw_haar (n : ℕ) : (torusLaw n).IsAddHaarMeasure := by
  let μ : Measure (Additive rotations) := rotationLaw
  let ν := Measure.pi (fun _ : Fin n => (volume : Measure Phase))
  haveI : ν.IsAddLeftInvariant := by unfold ν; infer_instance
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  haveI : MeasurableAdd (Additive rotations) :=
    ⟨fun _ => (continuous_const.add continuous_id).measurable,
      fun _ => (continuous_id.add continuous_const).measurable⟩
  haveI : IsProbabilityMeasure μ := rotationLaw_probability
  haveI : μ.IsAddLeftInvariant := ⟨fun x => map_mul_left_eq_self rotationLaw x.toMul⟩
  change (μ.prod ν).IsAddHaarMeasure
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior (μ.prod ν) univ
    isCompact_univ (by simp) (by simp) (measure_ne_top _ _)

variable {r n : ℕ}

def jointAngles (r : ℕ) (θ : Phase) : Blocks r → Phase :=
  Fin.cons (α := fun _ => Phase) θ (circleAngles r)

@[simp] theorem jointAngles_zero (r : ℕ) (θ : Phase) : jointAngles r θ 0 = θ :=
  Fin.cons_zero _ _

@[simp] theorem jointAngles_succ (r : ℕ) (θ : Phase) (i : Fin (r+2)) :
    jointAngles r θ i.succ = circleAngles r i := Fin.cons_succ _ _ _

theorem jointAngles_forward (r : ℕ) {θ : Phase} (hd : DenseRange (fun k : ℕ => k • θ))
    (i : Blocks r) : DenseRange (fun k : ℕ => k • jointAngles r θ i) := by
  cases i using Fin.cases with
  | zero => simpa only [jointAngles_zero] using hd
  | succ i => simpa only [jointAngles_succ] using circleAngles_forward r i

theorem jointAngles_family (r : ℕ) (θ : Phase) :
    (fun i => circleLaw (jointAngles r θ i)) = circleFamily r (circleLaw θ) := by
  funext i
  cases i using Fin.cases <;> simp

def torusShift [NeZero n] (θ : Fin n → Phase) (w : Fin n → ℤ) : Torus n := phaseStep θ w

def torusHom (θ : Blocks r → Phase) : Additive (Parameters r) →+ Torus (r+3) where
  toFun x := torusShift θ (weights x.toMul)
  map_zero' := by
    change torusShift θ (weights (1 : Parameters r)) = _
    rw [weights_one]
    apply Prod.ext
    · change rotor ^ (0 : ℤ) = 1
      simp
    · funext i; simp [torusShift, phaseStep]
  map_add' x y := by
    change torusShift θ (weights (x.toMul * y.toMul)) = _
    rw [weights_mul]
    apply Prod.ext
    · exact zpow_add rotor (weights x.toMul 1) (weights y.toMul 1)
    · funext i
      simp only [torusShift, phaseStep, Pi.add_apply]
      rw [add_sub_add_comm, add_smul]
      rfl

private def insertPhase (x : Phase) (z : Torus n) : Torus (n+1) :=
  (z.1, Fin.cons (α := fun _ => Phase) x z.2)

private theorem continuous_insertPhase (x : Phase) :
    Continuous (insertPhase (n := n) x) := by
  apply continuous_fst.prodMk
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using (continuous_const (X := Torus n) (y := x))
  | succ i =>
    simp only [Fin.cons_succ]
    exact (continuous_apply i).comp continuous_snd

private theorem second_torus_step (r : ℕ) (θ : Phase) (k : ℤ) :
    torusHom (jointAngles r θ) (k • Additive.ofMul (secondGenerator r)) =
      insertPhase 0 (Additive.ofMul (rotor ^ k),
        fun i => k • (restGaps (auxWeight r) i • circleAngles r i)) := by
  rw [map_zsmul]
  apply Prod.ext
  · change (rotor ^ (weights (secondGenerator r) 1)) ^ k = rotor ^ k
    rw [secondGenerator_rotor, zpow_one]
  · funext i
    cases i using Fin.cases with
    | zero =>
      change k • ((weights (secondGenerator r) 0 - weights (secondGenerator r) (0+1)) •
        jointAngles r θ 0) = (insertPhase 0 _).2 0
      simp [insertPhase, secondGenerator_fix]
    | succ i =>
      change k • ((weights (secondGenerator r) i.succ - weights (secondGenerator r) (i.succ+1)) •
        jointAngles r θ i.succ) = (insertPhase 0 _).2 i.succ
      simp [weights_second_eq_aux, insertPhase, restGaps]

private theorem torus_kernel_mem (r : ℕ) (θ : Phase) (z : Torus (r+3)) (hz : z.2 0 = 0) :
    z ∈ (torusHom (jointAngles r θ)).range.topologicalClosure := by
  let H := (torusHom (jointAngles r θ)).range.topologicalClosure
  have hc : IsClosed (H : Set (Torus (r+3))) := AddSubgroup.isClosed_topologicalClosure _
  let f : ℤ → Torus (r+2) := fun k =>
    (Additive.ofMul (rotor ^ k), fun i => k • (restGaps (auxWeight r) i • circleAngles r i))
  have hd : DenseRange f := circleAngles_dense r
  let z' : Torus (r+2) := (z.1, fun i => z.2 i.succ)
  have he : insertPhase 0 z' = z := by
    refine Prod.ext rfl ?_
    funext i
    cases i using Fin.cases <;> simp [insertPhase, z', hz]
  rw [← he]
  exact hd.induction_on (p := fun y => insertPhase 0 y ∈ H) z'
    (hc.preimage (continuous_insertPhase _))
    (fun k => AddSubgroup.le_topologicalClosure _ ⟨_, second_torus_step r θ k⟩)

theorem jointAngles_dense (r : ℕ) {θ : Phase} (hd : DenseRange (fun k : ℕ => k • θ)) :
    DenseRange (fun a : Parameters r => torusShift (jointAngles r θ) (weights a)) := by
  let T := torusHom (jointAngles r θ)
  let H := T.range.topologicalClosure
  have hc : IsClosed (H : Set (Torus (r+3))) := AddSubgroup.isClosed_topologicalClosure _
  have memH (z : Torus (r+3)) (k : ℕ) (hz : z.2 0 = k • θ) : z ∈ H := by
    let x := Additive.ofMul (firstGenerator r ^ k)
    have hx : (T x).2 0 = k • θ := by
      change (weights (firstGenerator r ^ k) 0 - weights (firstGenerator r ^ k) (0+1)) •
        jointAngles r θ 0 = _
      rw [zero_add, weights_pow, weights_pow, ← mul_sub, firstGenerator_gap, mul_one,
        jointAngles_zero, natCast_zsmul]
    have hsub : z - T x ∈ H := torus_kernel_mem r θ _ (by
      change z.2 0 - (T x).2 0 = 0
      rw [hz, hx, sub_self])
    exact (sub_add_cancel z (T x)) ▸ H.add_mem hsub
      (AddSubgroup.le_topologicalClosure _ ⟨x, rfl⟩)
  intro z
  let z' : Torus (r+2) := (z.1, fun i => z.2 i.succ)
  have he : insertPhase (z.2 0) z' = z := by
    refine Prod.ext rfl ?_
    funext i
    cases i using Fin.cases <;> simp [insertPhase, z']
  have hi : Continuous (fun x => insertPhase x z') := by
    apply continuous_const.prodMk
    apply continuous_pi
    intro i
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  have hz : insertPhase (z.2 0) z' ∈ H :=
    hd.induction_on (p := fun y => insertPhase y z' ∈ H) (z.2 0)
      (hc.preimage hi) (fun k => memH _ k (by simp [insertPhase]))
  rw [he] at hz
  change z ∈ T.range.topologicalClosure at hz
  exact hz

end BinaryShift
