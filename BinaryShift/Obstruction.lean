module

public import BinaryShift.Weights
public import BinaryShift.Support
public import BinaryShift.Factor
public import BinaryShift.Laws

@[expose] public section


/-! # The finite-index assertion of Theorem 2(ii)

The input law here is more general than the one in the paper. Its twist
coordinate can have any nonatomic law, and the independent binary processes
need only be stationary with nonatomic futures. No ergodicity is required.
-/
noncomputable section
namespace BinaryShift
open Cycle MeasureTheory Set
universe u

variable {s r : ℕ} [NeZero s]

/-- The orbit based at gΓ. -/
def orbit (L : Subgroup (Ambient (Idx s))) (g : Ambient (Idx s)) :
    Set (Space (Idx s)) :=
  {x | ∃ l : L, x = QuotientGroup.mk (l.val * g)}

/-- The stabilizer hypothesis is tested at the given basepoint. The rank
condition concerns the group image, before projection to the target cosets. -/
def Invisible (A : Subgroup (Parameters r))
    (L : Subgroup (Ambient (Idx (r+3)))) (hA : ∀ a ∈ A, acting r a ∈ L)
    (g : Ambient (Idx (r+3))) : Prop :=
  ∀ (P : Type u) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [FirstCountableTopology P]
    (φ : L →* P), Continuous φ →
    NoDiscreteCopy (r+2) (φ.comp (restricted A L hA)).range →
    ∀ B : Subgroup P, IsClosed (B : Set P) →
    (∀ l : L, g⁻¹ * l.val * g ∈ lattice (Idx (r+3)) → φ l ∈ B) →
    ∃ c : P ⧸ B, ∀ l : L,
      (QuotientGroup.mk (l.val * g) : Space (Idx (r+3))) ∈ carrierSet (r+3) →
        (QuotientGroup.mk (φ l) : P ⧸ B) = c

theorem orbit_from_support (L : Subgroup (Ambient (Idx s))) (g : Ambient (Idx s))
    (hd : ∀ a : Ambient (Idx s), (∃ x : Fin s → ℝ, realMap a = unipotent x) → a ∈ L)
    (hne : ∃ p : Model s, phi p ∈ orbit L g) :
    (∃ m : L, m.val * g ∈ lattice (Idx s)) ∧ carrierSet s ⊆ orbit L g := by
  obtain ⟨p,l,hl⟩ := hne
  let v : L := ⟨representative p, hd _ ⟨_, real_representative p⟩⟩
  let m := v⁻¹ * l
  have hm : m.val * g ∈ lattice (Idx s) := by
    change v.val⁻¹ * l.val * g ∈ _
    rw [mul_assoc]
    exact coset_eq.mp hl
  refine ⟨⟨m,hm⟩, ?_⟩
  rintro _ ⟨q,rfl⟩
  refine ⟨⟨representative q, hd _ ⟨_, real_representative q⟩⟩ * m, ?_⟩
  change phi q = QuotientGroup.mk (representative q * m.val * g)
  rw [mul_assoc, QuotientGroup.mk_mul_of_mem _ hm]
  rfl

theorem invisible_from_support (A : Subgroup (Parameters r)) [A.FiniteIndex]
    (L : Subgroup (Ambient (Idx (r+3)))) (hA : ∀ a ∈ A, acting r a ∈ L)
    (g : Ambient (Idx (r+3)))
    (hd : ∀ a : Ambient (Idx (r+3)), (∃ x : Blocks r → ℝ, realMap a = unipotent x) → a ∈ L)
    (m : L) (hm : m.val * g ∈ lattice (Idx (r+3))) : Invisible.{u} A L hA g := by
  intro P _ _ _ _ _ φ hc hlow B hb hB
  let f := (restricted A L hA).comp (indexMap A)
  have hlo : NoDiscreteCopy (r+2) (φ.comp f).range := by
    rintro ⟨j,hj,hj',hj''⟩
    apply hlow
    refine ⟨j,hj,hj',hj''.trans ?_⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨indexMap A x,rfl⟩
  refine ⟨QuotientGroup.mk (φ m), fun l hl => Eq.symm ?_⟩
  exact lower_rank_factor_on_carrier f _ (index_weights_injective A)
    (fun x => weights_zero (indexMap A x).val) (fun _ => rfl) hd φ hc hlo B hb g m hm hB l hl

variable {η : Blocks r → Measure Bits} [∀ i, IsProbabilityMeasure (η i)]

/-- **Theorem 2(ii)** on the independent product model. No support,
lattice, generation or contraction hypothesis is left to the caller.
The statement holds simultaneously for all absolutely continuous laws. -/
theorem finite_index_obstruction
    (hinv : ∀ i, MeasurePreserving (shift 1) (η i) (η i)) (ha : ∀ i, AtomlessFuture (η i))
    {ν : Measure (carrierSet (r+3))} (hν : ν ≪ carrierLaw rotationLaw η)
    (A : Subgroup (Parameters r)) [A.FiniteIndex]
    (L : Subgroup (Ambient (Idx (r+3)))) (hL : IsClosed (L : Set (Ambient (Idx (r+3)))))
    (hA : ∀ a ∈ A, acting r a ∈ L) (g : Ambient (Idx (r+3)))
    (hpos : 0 < ν {x | x.val ∈ orbit L g}) :
    carrierSet (r+3) ⊆ orbit L g ∧ Invisible.{u} A L hA g := by
  have hμ : 0 < carrierLaw rotationLaw η {x | x.val ∈ orbit L g} :=
    pos_iff_ne_zero.mpr fun he => hpos.ne' (hν he)
  rw [carrierLaw, parametrization.isClosedEmbedding.measurableEmbedding.map_apply] at hμ
  have hd := support_group (μ := rotationLaw) (by omega : 2 ≤ r+3)
    hinv ha L hL g hμ (finite_index_gaps A L hA)
  obtain ⟨⟨m,hm⟩,hs⟩ := orbit_from_support L g hd (nonempty_of_measure_ne_zero hμ.ne')
  exact ⟨hs, invisible_from_support A L hA g hd m hm⟩

end BinaryShift
