import RealizationDiagonal

/-! # Positive and negative bracket words

Both signs use the positive letter sum as index. Its simple coroot
pairing is at most its height. Equality forces a single letter whenever
the bracket is nonzero.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}
  {L M : Type} [Field L] [AddCommGroup M] [Module L M]
  {a : F.P} {X : Module.End L M} {R : Node d → Module.End L M}

inductive Nest (R : Node d → Module.End L M) : F.P → Module.End L M → Prop
  | letter (i : Node d) : Nest R i.val (R i)
  | more (i : Node d) {a : F.P} {X : Module.End L M} (h : Nest R a X) :
    Nest R (i.val+a) (br (R i) X)

def strict (R : Node d → Module.End L M) : Submodule L (Module.End L M) :=
  Submodule.span L {X | ∃ a, Nest R a X}

theorem Nest.mem (h : Nest R a X) : X ∈ strict R := Submodule.subset_span ⟨a,h⟩

theorem Nest.cone (h : Nest R a X) :
    a ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
  induction h with
  | letter i => exact AddSubmonoid.subset_closure i.property
  | more i _ ih => exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure i.property) ih

theorem Nest.positive (h : Nest R a X) (hp : d.PositiveHeights) : 0 < d.height a := by
  induction h with
  | letter i => exact hp _ (nodeRoot i)
  | more i _ ih => rw [d.height_add];exact add_pos (hp _ (nodeRoot i)) ih

theorem Nest.bound [Infinite K] (h : Nest R a X) (hs : d.RootSupport) (hd : d.NoDouble)
    (j : Node d) :
    Lattice.pair a (d.coroot j.val) ≤ d.height a ∧
      (d.height a ≤ Lattice.pair a (d.coroot j.val) →
        X = 0 ∨ (a = j.val ∧ X = R j)) := by
  have hl (i : Node d) : Lattice.pair i.val (d.coroot j.val) ≤ d.height i.val ∧
      (d.height i.val ≤ Lattice.pair i.val (d.coroot j.val) → i = j) := by
    rw [hs.height_simple hd i.property]
    by_cases e : i = j
    · subst i
      rw [(d.reflection _ (nodeRoot j)).1]
      exact ⟨le_rfl,fun _ => rfl⟩
    have := hs.subsystem.simple_obtuse j.property i.property
      (fun hz => e (Subtype.ext hz.symm))
    exact ⟨by omega,fun h => by omega⟩
  induction h with
  | letter i =>
    refine ⟨(hl i).1,fun he => ?_⟩
    rw [(hl i).2 he]
    exact .inr ⟨rfl,rfl⟩
  | more i h ih =>
    rw [add_pair,d.height_add]
    have hi := (hl i).1
    refine ⟨add_le_add hi ih.1,fun he => .inl ?_⟩
    rw [(hl i).2 (by omega)]
    rcases ih.2 (by omega) with hz|⟨_,hz⟩
    · rw [hz,map_zero]
    rw [hz,br_self]

theorem strict_closed (i : Node d) (hx : X ∈ strict R) : br (R i) X ∈ strict R := by
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨_,h⟩ := h;exact (h.more i).mem
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [map_add];exact Submodule.add_mem _ h g
  | smul c _ _ h => rw [map_smul];exact Submodule.smul_mem _ c h

namespace Operators
variable (S : Operators d L M)

def cartan : Submodule L (Module.End L M) := Submodule.span L (Set.range S.H)

def space : Submodule L (Module.End L M) := S.cartan ⊔ strict S.rise ⊔ strict S.fall

theorem cartan_le : S.cartan ≤ S.space := le_sup_left.trans le_sup_left
theorem positive_le : strict S.rise ≤ S.space := le_sup_right.trans le_sup_left
theorem negative_le : strict S.fall ≤ S.space := le_sup_right

theorem H_mem (y : F.Y) : S.H y ∈ S.cartan := Submodule.subset_span ⟨y,rfl⟩

theorem H_shift (y : F.Y) : S.Shift 0 (S.H y) := by
  intro b x hx
  rw [add_zero,S.H_apply _ hx]
  exact S.pure_smul hx _

theorem positive_shift (h : Nest S.rise a X) : S.Shift a X := by
  induction h with
  | letter i => exact S.rise_shift i
  | more i _ ih => exact (S.rise_shift i).bracket ih

theorem negative_shift (h : Nest S.fall a X) : S.Shift (-a) X := by
  induction h with
  | letter i => exact S.fall_shift i
  | more i _ ih => rw [neg_add];exact (S.fall_shift i).bracket ih

#print axioms Nest.bound
#print axioms positive_shift
end Operators
end PhaseTwo.Manuscript.Forms.Construction
