import ProjBridgeCoordinates

/-! Recover transition functions from any actual invertible sheaf over P.
Coordinates on an overlap satisfy cᵢ = gᵢⱼ cⱼ. -/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas ModSheaf
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {L : ModSheaf P} {U V : Opens Y}

structure Frames (L : ModSheaf P) (ι : Type) where
  U : ι → Opens Y
  cover : ∀ y, ∃ i, y ∈ U i
  basis : ∀ i, L.obj (U i)
  free : ∀ i, Frame (basis i)

namespace Frames

theorem exists_of_invertible (h : Invertible L) : Nonempty (Frames L Y) := by
  choose W hw t ht using h
  exact ⟨⟨W, fun y => ⟨y,hw y⟩,t,ht⟩⟩

theorem invertible (F : Frames L ι) : Invertible L := by
  intro y
  obtain ⟨i, hi⟩ := F.cover y
  exact ⟨_,hi,_,F.free i⟩

variable (F : Frames L ι)

def changeOfBasis (i j : ι) : P.obj (F.U i ⊓ F.U j) :=
  (Frame.trivial (F.free i) inf_le_left).symm (L.res inf_le_right (F.basis j))

theorem restrict_change (i j : ι) (hi : U ≤ F.U i) (hj : U ≤ F.U j) :
    P.res (le_inf hi hj) (F.changeOfBasis i j) =
      (Frame.trivial (F.free i) hi).symm (L.res hj (F.basis j)) := by
  rw [changeOfBasis, ← Frame.natural (F.free i) inf_le_left (le_inf hi hj), L.comp]

theorem coordinate_change (i j : ι) (hi : U ≤ F.U i) (hj : U ≤ F.U j) (s : L.obj U) :
    (Frame.trivial (F.free i) hi).symm s =
      P.res (le_inf hi hj) (F.changeOfBasis i j) * (Frame.trivial (F.free j) hj).symm s := by
  rw [F.restrict_change i j hi hj, mul_comm, ← smul_eq_mul, ← map_smul,
    Frame.expansion (F.free j) hj s]

def transition : LineBundleCover P.stalks ι where
  U := F.U
  cover := F.cover
  g i j := P.toSec _ (F.changeOfBasis i j)
  one i y hi := by
    have ho : F.changeOfBasis i i = 1 := by
      apply (Frame.trivial (F.free i) (inf_le_left : F.U i ⊓ F.U i ≤ F.U i)).injective
      rw [changeOfBasis, LinearEquiv.apply_symm_apply, Frame.trivial_apply (F.free i) inf_le_left, one_smul]
    rw [ho, map_one]
    rfl
  cocycle i j k y hi hj hk := by
    let V := (F.U i ⊓ F.U j) ⊓ F.U k
    have u : V ≤ F.U i := inf_le_left.trans inf_le_left
    have v : V ≤ F.U j := inf_le_left.trans inf_le_right
    have w : V ≤ F.U k := inf_le_right
    have he := F.coordinate_change i j u v (L.res w (F.basis k))
    rw [← F.restrict_change i k u w, ← F.restrict_change j k v w] at he
    have h := congrArg (P.toSec V) he
    rw [map_mul, P.natural, P.natural, P.natural] at h
    exact congrArg (fun s : Sec P.stalks V => s.val ⟨y,⟨hi,hj⟩,hk⟩) h.symm

end Frames
end ProjBridge
end
