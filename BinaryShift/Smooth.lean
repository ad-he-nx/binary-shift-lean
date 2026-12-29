module

public import BinaryShift.SmoothChart

@[expose] public section


/-!
# A single smooth ambient digit observable

The compact sets cut out by the two values of the symbol at time zero are
disjoint. Combining finitely many local bumps by `f + g - f g` produces a
function equal to one on the first compact set and zero on the other.
No probability law is used in this construction.
-/

open Filter Topology Set
open scoped ContDiff

noncomputable section
namespace BinaryShift
open Cycle

variable {s : ℕ}

private theorem merge_bumps {F G : Space (Idx s) → ℝ}
    (hF : SmoothObservable F) (hG : SmoothObservable G) :
    SmoothObservable (F + G - F * G) := by
  intro a
  obtain ⟨f, hf, he⟩ := hF a
  obtain ⟨g, hg, he'⟩ := hG a
  refine ⟨_, (hf.add hg).sub (hf.mul hg), ?_⟩
  filter_upwards [he, he'] with b hb hb'
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hb, hb']

/-- Smooth separation of a compact set from a disjoint closed set. -/
theorem smooth_separation {A B : Set (Space (Idx s))}
    (ha : IsCompact A) (hb : IsClosed B) (hd : Disjoint A B) :
    ∃ F : Space (Idx s) → ℝ, SmoothObservable F ∧ HasCompactSupport F ∧
      (∀ x ∈ B, F x = 0) ∧ ∀ x ∈ A, F x = 1 := by
  classical
  have hex (a : A) := exists_smooth_bump a.val
    (hb.isOpen_compl.mem_nhds (show a.val ∉ B from fun h => disjoint_left.mp hd a.property h))
  choose f hs hc hz ho using hex
  let V := fun a : A => interior {x | f a x = 1}
  obtain ⟨t, ht⟩ := ha.elim_finite_subcover V (fun _ => isOpen_interior) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (ho ⟨x,hx⟩)⟩)
  have hfin (u : Finset A) :
      ∃ F : Space (Idx s) → ℝ, SmoothObservable F ∧ HasCompactSupport F ∧
        (∀ x ∈ B, F x = 0) ∧ (∀ a ∈ u, ∀ x ∈ V a, F x = 1) := by
    induction u using Finset.induction_on with
    | empty =>
      refine ⟨0, fun _ => ⟨fun _ => 0, contDiff_const, Eventually.of_forall fun _ => rfl⟩,
        HasCompactSupport.intro isCompact_empty (fun _ _ => rfl), fun _ _ => rfl, ?_⟩
      simp
    | @insert a u _ ih =>
      obtain ⟨g, hg, hk, hg0, hg1⟩ := ih
      refine ⟨f a + g - f a * g, merge_bumps (hs a) hg,
        ((hc a).add hk).sub hk.mul_left, ?_, ?_⟩
      · intro x hx
        have hfx := hz a x (show x ∉ Bᶜ from fun h => h hx)
        simp [hfx, hg0 x hx]
      · intro b hb' x hx
        rcases Finset.mem_insert.mp hb' with rfl | hu
        · have hh : f b x = 1 := interior_subset (s := {y | f b y = 1}) hx
          simp [hh]
        · simp [hg1 b hu x hx]
  obtain ⟨F, hF, hk, hF0, hF1⟩ := hfin t
  refine ⟨F, hF, hk, hF0, fun x hx => ?_⟩
  obtain ⟨a, ha', hx'⟩ := mem_iUnion₂.mp (ht hx)
  exact hF1 a ha' x hx'

variable [NeZero s]

/-- Cylinder sets viewed in the ambient two-place quotient. -/
def digitCylinder (s : ℕ) [NeZero s] (b : Bool) : Set (Space (Idx s)) :=
  phi '' {p : Model s | p.2 0 0 = b}

theorem compact_digitCylinder (b : Bool) : IsCompact (digitCylinder s b) := by
  have hc : Continuous (fun p : Model s => p.2 0 0) :=
    (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
  exact (isClosed_eq hc continuous_const).isCompact.image continuous_phi

theorem disjoint_digitCylinders : Disjoint (digitCylinder s true) (digitCylinder s false) := by
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  obtain rfl := phi_injective he
  have h : true = false := Eq.trans (Eq.symm hp) hq
  cases h

/-- **Theorem 2(i), smooth digit.** This is an ambient observable with
compact support. It reads the prescribed symbol on the entire carrier. -/
theorem exists_smooth_digit (s : ℕ) [NeZero s] :
    ∃ F : Space (Idx s) → ℝ, SmoothObservable F ∧ HasCompactSupport F ∧
      ∀ x : carrierSet s, F x.val = (digit (readShift x) 0 : ℝ) := by
  obtain ⟨F, hF, hk, h₀, h₁⟩ := smooth_separation (compact_digitCylinder (s := s) true)
    (compact_digitCylinder false).isClosed disjoint_digitCylinders
  refine ⟨F,hF,hk,fun x => ?_⟩
  obtain ⟨p,rfl⟩ := parametrization.surjective x
  rw [parametrization_apply, readShift_apply]
  cases h : p.2 0 0
  · simpa only [digit, h, Bool.false_eq_true, ite_false, Nat.cast_zero] using
      h₀ _ ⟨p,h,rfl⟩
  · simpa only [digit, h, ite_true, Nat.cast_one] using h₁ _ ⟨p,h,rfl⟩

/-- All signed shifts read by the same smooth compactly supported function. -/
theorem exists_smooth_shift_observable (s : ℕ) [NeZero s] :
    ∃ F : Space (Idx s) → ℝ, SmoothObservable F ∧ HasCompactSupport F ∧
      ∀ (w : Fin s → ℤ) (hw : ∑ i, w i = 0) (p : Model s),
        F (diagAct w hw • phi p) = (digit (p.2 0) (w 0 - w 1) : ℝ) := by
  obtain ⟨F,hF,hk,h⟩ := exists_smooth_digit s
  refine ⟨F,hF,hk,fun w hw p => ?_⟩
  rw [equivariant, ← parametrization_apply, h, readShift_apply]
  simp [modelAct, digit]

end BinaryShift
