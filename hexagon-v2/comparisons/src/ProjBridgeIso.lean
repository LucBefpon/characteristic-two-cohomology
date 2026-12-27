import ProjBridgeFrames
import ProjBridgePowers

/-! Comparing an arbitrary line sheaf, on every open, to the power-one
sheaf built from its transition functions. -/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas ModSheaf
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E Y ι κ : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {L M : ModSheaf P} {U V : Opens Y}

namespace ModSheaf.Hom
variable (f : Hom L M) {W : ι → Opens Y} (cov : ∀ y, ∃ i, y ∈ W i)
    (loc : ∀ i, ∀ V ≤ W i, Function.Bijective (f.app V))

include cov loc in
theorem bijective (U : Opens Y) : Function.Bijective (f.app U) := by
  have hc : ∀ x : U, ∃ i, x.val ∈ (U ⊓ W i : Opens Y) := by
    intro x
    obtain ⟨i, hi⟩ := cov x.val
    exact ⟨i,x.property,hi⟩
  constructor
  · intro s t e
    apply local_ext (fun i => U ⊓ W i) (fun _ => inf_le_left) hc
    intro i
    apply (loc i _ inf_le_right).injective
    rw [f.natural, f.natural, e]
  · intro s
    choose t ht using fun i => (loc i (U ⊓ W i) inf_le_right).surjective (M.res inf_le_left s)
    obtain ⟨z,hz,_⟩ := L.glue (fun i => U ⊓ W i) (fun _ => inf_le_left) hc t (by
      intro i j
      apply (loc i _ (inf_le_left.trans inf_le_right)).injective
      rw [f.natural, f.natural, ht, ht, M.comp, M.comp])
    refine ⟨z, local_ext (fun i => U ⊓ W i) (fun _ => inf_le_left) hc (fun i => ?_)⟩
    rw [← f.natural, hz, ht]

def isoOfFrames (F : Frames L ι) (h : ∀ i, Frame (f.app _ (F.basis i))) : Iso L M where
  app U := LinearEquiv.ofBijective (f.app U) (f.bijective F.cover (by
    intro i V j
    have he : f.app V = (Frame.trivial (h i) j).toLinearMap.comp
        (Frame.trivial (F.free i) j).symm.toLinearMap := by
      apply LinearMap.ext
      intro s
      change f.app V s = (Frame.trivial (F.free i) j).symm s • M.res j (f.app _ (F.basis i))
      rw [← f.natural, ← map_smul, Frame.expansion (F.free i) j s]
    rw [he]
    exact (Frame.trivial (h i) j).bijective.comp (Frame.trivial (F.free i) j).symm.bijective) U)
  natural := f.natural

end ModSheaf.Hom

namespace Frames
variable (F : Frames L ι)

def component (U : Opens Y) (i : ι) (s : L.obj U) : P.obj (U ⊓ F.U i) :=
  (Frame.trivial (F.free i) inf_le_right).symm (L.res inf_le_left s)

theorem component_res (s : L.obj U) (i : ι) (h : V ≤ U) (k : V ≤ F.U i) :
    P.res (le_inf h k) (F.component U i s) = (Frame.trivial (F.free i) k).symm (L.res h s) := by
  rw [component, ← Frame.natural (F.free i) inf_le_right (le_inf h k), L.comp]

def coordinates (U : Opens Y) (s : L.obj U) : Power F.transition 1 U :=
  ⟨fun i => P.toSec _ (F.component U i s), by
    intro i j y hy hi hj
    let A := (U ⊓ F.U i) ⊓ F.U j
    have u : A ≤ U := inf_le_left.trans inf_le_left
    have v : A ≤ F.U i := inf_le_left.trans inf_le_right
    have w : A ≤ F.U j := inf_le_right
    have he := F.coordinate_change i j v w (L.res u s)
    rw [← F.component_res s i u v, ← F.component_res s j u w] at he
    have e := congrArg (P.toSec A) he
    rw [map_mul, P.natural, P.natural, P.natural] at e
    rw [pow_one]
    exact congrArg (fun z : Sec P.stalks A => z.val ⟨y,⟨hy,hi⟩,hj⟩) e⟩

def toPower : Hom L (powerSheaf F.transition 1) where
  app U := {
    toFun := F.coordinates U
    map_add' := by
      intro s t
      refine Subtype.ext (funext fun i => ?_)
      change P.toSec _ (F.component U i (s+t)) =
        P.toSec _ (F.component U i s) + P.toSec _ (F.component U i t)
      rw [component, map_add, map_add, map_add]
      rfl
    map_smul' := by
      intro a s
      refine Subtype.ext (funext fun i => ?_)
      change P.toSec _ (F.component U i (a • s)) =
        restrict (inf_le_left : U ⊓ F.U i ≤ U) (P.toSec U a) * P.toSec _ (F.component U i s)
      rw [component, L.scale, map_smul, smul_eq_mul, map_mul, P.natural]
      rfl }
  natural {U V} h s := by
    refine Subtype.ext (funext fun i => ?_)
    change P.toSec _ (F.component V i (L.res h s)) =
      restrict (inf_le_inf_right (F.U i) h) (P.toSec _ (F.component U i s))
    rw [← P.natural, component, component, ← Frame.natural (F.free i) inf_le_right (inf_le_inf_right (F.U i) h), L.comp, L.comp]

theorem sends_basis (i : ι) :
    F.toPower.app (F.U i) (F.basis i) = Power.basis F.transition 1 i := by
  refine Subtype.ext (funext fun j => ?_)
  change P.toSec _ (F.component _ j (F.basis i)) =
    restrict (le_inf inf_le_right inf_le_left : F.U i ⊓ F.U j ≤ F.U j ⊓ F.U i)
      (P.toSec _ (F.changeOfBasis j i)) ^ 1
  erw [pow_one]
  rw [← P.natural, F.restrict_change j i inf_le_right inf_le_left]
  rfl

variable {T : κ → Subalgebra K E} [∀ i, IsFractionRing (T i) E]

def iso (a : P.Cover T) : Iso L (powerSheaf F.transition 1) :=
  F.toPower.isoOfFrames F (fun i => by
    rw [F.sends_basis]
    exact Power.frame a F.transition 1 i)

end Frames
end ProjBridge
end
