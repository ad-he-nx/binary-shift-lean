module

public import BinaryShift.Laws
public import Mathlib.Dynamics.Ergodic.Action.OfMinimal

@[expose] public section


/-! The rotation on the compact twist group is ergodic for its Haar probability. -/

open MeasureTheory Set Topology

namespace BinaryShift

instance secondCountable_rotations : SecondCountableTopology rotations := by
  let f : rotations → ℤ_[3] := fun u => u.val.val
  have hc : Continuous f := Units.continuous_val.comp continuous_subtypeVal
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (Units.ext h)
  exact (hc.isClosedEmbedding hi).isEmbedding.secondCountableTopology

theorem rotor_dense : DenseRange (fun k : ℤ => rotor ^ k) := by
  intro u
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  have hu : u.val ∈ closure (Subgroup.zpowers four : Set ℤ_[3]ˣ) := u.property
  rw [Subgroup.coe_zpowers] at hu
  exact hu

theorem rotor_ergodic : Ergodic (fun u => rotor * u) rotationLaw :=
  ergodic_mul_left_of_denseRange_zpow rotor_dense rotationLaw

end BinaryShift
