import ProjBridgeFrames
import ProjBridgePowers

/-! Frames of power sheaves, transported frames and a common
Cartier presentation for any two sets of frames of one sheaf. -/
noncomputable section
namespace ProjBridge.Frames
open TopologicalSpace Char2Atlas ModSheaf
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K E Y ι κ τ : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {L N : ModSheaf P} {T : τ → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T)

def ofPower (D : LineBundleCover P.stalks ι) : Frames (powerSheaf D 1) ι where
  U := D.U
  cover := D.cover
  basis := Power.basis D 1
  free := Power.frame a D 1

theorem ofPower_overlap (D : LineBundleCover P.stalks ι) (i j : ι) :
    (ofPower a D).transition.g i j = D.g i j := by
  let V := D.U i ⊓ D.U j
  let F := ofPower a D
  let b : P.obj V := F.changeOfBasis i j
  have h : b • Power.res (inf_le_left : V ≤ D.U i) (Power.basis D 1 i) =
      Power.res inf_le_right (Power.basis D 1 j) :=
    Frame.expansion (F.free i) inf_le_left ((powerSheaf D 1).res inf_le_right (F.basis j))
  apply sec_ext
  intro y
  have e := congrArg (fun u : Power D 1 V => (u.val i).val ⟨y.val,y.property,y.property.1⟩) h
  change (P.toSec V b).val y *
    ((Power.basis D 1 i).val i).val ⟨y.val,y.property.1,y.property.1⟩ =
    (D.g i j).val y ^ 1 at e
  rw [Power.basis_self D 1 i y.val y.property.1, mul_one, pow_one] at e
  exact e

private theorem fixed_equal {U : ι → Opens Y} {cov : ∀ y, ∃ i, y ∈ U i}
    {g g' : ∀ i j, Sec P.stalks (U i ⊓ U j)} {o c o' c'}
    (h : g = g') :
    (⟨U,cov,g,o,c⟩ : LineBundleCover P.stalks ι) = ⟨U,cov,g',o',c'⟩ := by
  cases h
  rfl

theorem ofPower_transition (D : LineBundleCover P.stalks ι) :
    (ofPower a D).transition = D := by
  have he := funext fun i => funext fun j => ofPower_overlap a D i j
  exact fixed_equal (P := P) (U := D.U) (cov := D.cover) (o := (ofPower a D).transition.one)
    (c := (ofPower a D).transition.cocycle) (o' := D.one) (c' := D.cocycle) he

variable (F : Frames L ι) (G : Frames L κ)

def transport (f : Iso L N) : Frames N ι where
  U := F.U
  cover := F.cover
  basis i := f.app _ (F.basis i)
  free i := f.frame (F.free i)

theorem transport_change (f : Iso L N) (i j : ι) :
    (F.transport f).changeOfBasis i j = F.changeOfBasis i j := by
  apply (Frame.trivial ((F.transport f).free i) inf_le_left).injective
  rw [changeOfBasis, LinearEquiv.apply_symm_apply]
  change N.res inf_le_right (f.app _ (F.basis j)) =
    F.changeOfBasis i j • N.res inf_le_left (f.app _ (F.basis i))
  rw [← f.natural, ← f.natural, ← map_smul]
  exact congrArg (f.app _) (Frame.expansion (F.free i) inf_le_left (L.res inf_le_right (F.basis j))).symm

theorem transport_transition (f : Iso L N) : (F.transport f).transition = F.transition := by
  have h : (F.transport f).transition.g = F.transition.g :=
    funext fun i => funext fun j => congrArg (P.toSec _) (F.transport_change f i j)
  exact fixed_equal (P := P) (U := F.U) (cov := F.cover)
    (o := (F.transport f).transition.one) (c := (F.transport f).transition.cocycle)
    (o' := F.transition.one) (c' := F.transition.cocycle) h

def union : Frames L (Sum ι κ) where
  U := Sum.elim F.U G.U
  cover x := by
    obtain ⟨i,hi⟩ := F.cover x
    exact ⟨.inl i,hi⟩
  basis k := match k with
    | .inl i => F.basis i
    | .inr j => G.basis j
  free k := by
    cases k with
    | inl i => exact F.free i
    | inr j => exact G.free j

include a in
theorem common [PreirreducibleSpace Y] (k : τ) :
    ∃ (M : CartierData P.stalks) (r : ι → E) (s : κ → E),
      F.transition.Presentation M r ∧ G.transition.Presentation M s := by
  obtain ⟨M,u,h⟩ := (F.union G).transition.present (a.charts k)
  exact ⟨M,u ∘ Sum.inl,u ∘ Sum.inr,
    ⟨fun i => h.frame (.inl i), fun i j => h.ratios (.inl i) (.inl j)⟩,
    ⟨fun i => h.frame (.inr i), fun i j => h.ratios (.inr i) (.inr j)⟩⟩

end ProjBridge.Frames
end
