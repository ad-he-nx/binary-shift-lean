module

public import BinaryShift.Model

@[expose] public section


/-! The diagonal action and its continuous binary factor, in every dimension. -/
noncomputable section
namespace BinaryShift
open Cycle

variable {s : ℕ} [NeZero s]

/-- We work in weight coordinates. The second weight is the exponent of 4. -/
def diagAct (w : Fin s → ℤ) (hw : ∑ i, w i = 0) : Ambient (Idx s) :=
  dilate three w hw * twist (unitAtThree (rotor ^ (w 1)))

def modelAct (w : Fin s → ℤ) (p : Model s) : Model s :=
  (rotor ^ (w 1) * p.1, fun i => shift (w i - w (i + 1)) (p.2 i))

theorem diagAct_add (v w : Fin s → ℤ) (hv : ∑ i, v i = 0) (hw : ∑ i, w i = 0)
    (h : ∑ i, (v+w) i = 0) :
    diagAct (v+w) h = diagAct v hv * diagAct w hw := by
  have hd : dilate three (v+w) h = dilate three v hv * dilate three w hw :=
    Subtype.ext (D_add _ _ _)
  unfold diagAct
  rw [hd, Pi.add_apply, zpow_add, map_mul, twist_mul, mul_assoc, ← mul_assoc (dilate three w hw),
    dilate_mul_twist, mul_assoc, mul_assoc]

theorem diagAct_zero : diagAct (0 : Fin s → ℤ) (by simp) = 1 := by
  have h : dilate three (0 : Fin s → ℤ) (by simp) = 1 := by
    apply Subtype.ext
    change D three _ = 1
    simp [D]
  simp [diagAct, h]

omit [NeZero s] in
theorem dilate_mem (w : Fin s → ℤ) (hw : ∑ i, w i = 0) :
    dilate three w hw ∈ lattice (Idx s) := by
  apply mem_lattice.mpr
  intro i j
  change D three w i j ∈ integers
  rw [D, Matrix.diagonal_apply]
  split
  · exact three_pow_mem _
  · exact integers.zero_mem

/-- All blockwise carries belong to a single right lattice element. -/
theorem equivariant (w : Fin s → ℤ) (hw : ∑ i, w i = 0) (p : Model s) :
    diagAct w hw • phi p = phi (modelAct w p) := by
  let y := fun i : Fin s => (↑(three ^ (w i - w (i + 1))) : Places) * codes p.2 i
  let z := codes (modelAct w p).2
  have h : unipotent (y - z) ∈ lattice (Idx s) :=
    unipotent_mem fun _ => code_iterate _ _
  have hu : unipotent y = unipotent z * unipotent (y - z) := by
    rw [← unipotent_add, add_sub_cancel]
  change QuotientGroup.mk (diagAct w hw * representative p) =
    (QuotientGroup.mk (representative (modelAct w p)) : Space (Idx s))
  unfold representative diagAct
  rw [← mul_assoc, mul_assoc (dilate three w hw), ← twist_mul, ← map_mul,
      dilate_mul_twist, mul_assoc, dilate_mul_unipotent, ← mul_assoc,
      QuotientGroup.mk_mul_of_mem _ (dilate_mem w hw)]
  change QuotientGroup.mk (_ * unipotent y) =
    (QuotientGroup.mk (_ * unipotent z) : Space (Idx s))
  rw [hu, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ h]
  rfl

def parametrization : Model s ≃ₜ carrierSet s :=
  phi_embedding.isEmbedding.toHomeomorph

theorem parametrization_apply (p : Model s) :
    (parametrization p).val = phi p := rfl

def readShift (x : carrierSet s) : Bits := (parametrization.symm x).2 0

theorem continuous_readShift : Continuous (readShift (s := s)) :=
  (continuous_apply 0).comp parametrization.symm.continuous.snd

theorem readShift_apply (p : Model s) : readShift (parametrization p) = p.2 0 := by
  simp [readShift]

theorem readShift_surjective : Function.Surjective (readShift (s := s)) := by
  intro e
  exact ⟨parametrization (1, fun _ => e), readShift_apply _⟩

/-- The diagonal element acts on the entire compact set. -/
def onCarrier (w : Fin s → ℤ) (x : carrierSet s) : carrierSet s :=
  parametrization (modelAct w (parametrization.symm x))

theorem onCarrier_val (w : Fin s → ℤ) (hw : ∑ i, w i = 0) (x : carrierSet s) :
    (onCarrier w x).val = diagAct w hw • x.val := by
  obtain ⟨p,rfl⟩ := parametrization.surjective x
  rw [onCarrier, Homeomorph.symm_apply_apply, parametrization_apply, parametrization_apply,
    equivariant]

theorem readShift_equivariant (w : Fin s → ℤ) (x : carrierSet s) :
    readShift (onCarrier w x) = shift (w 0 - w 1) (readShift x) := by
  rw [onCarrier, readShift_apply]
  simp [modelAct, readShift]

end BinaryShift
