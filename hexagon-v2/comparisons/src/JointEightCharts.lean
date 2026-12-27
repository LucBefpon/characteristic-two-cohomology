import JointEightField
import TargetBridgePatch
import ProjBridgeOverlaps

/-! Transfer the *finite* homogeneous-coordinate presentation into the
actual generic stalk.  No condition on the cover selected by LocallyFT. -/
noncomputable section
namespace JointEight
open TopologicalSpace Char2Atlas TargetBridge TargetBridge.LRS ProjBridge
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 120000

variable {K E Y Z ι : Type} [Field K] [CharP K 2] [Field E] [Algebra K E]
    [TopologicalSpace Y] [TopologicalSpace Z] {P : LRS K Y} {S : GivenSheaf K E Z}
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E] (a : S.Cover T)
    {f : Hom P (model a)} (hf : f.IsOpenImmersion) (g : Generic P)
    (hs : Function.Surjective f.pt) (p : Coordinates T)

theorem fraction (i : ι) : IsFractionRing (algebra a hf g hs i) g.E :=
  (pulled a hf hs i).image_fraction g (inhabited a hf hs i)

attribute [local instance] fraction

def coords : Coordinates (algebra a hf g hs) where
  x i := (fieldEquiv a hf g).symm (p.x i)
  nz i := fun he => p.nz i ((fieldEquiv a hf g).symm.injective (he.trans (map_zero _).symm))
  affines i := by
    rw [algebra_eq, p.affines, AlgHom.map_adjoin]
    congr 1
    ext t
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,(map_div₀ (fieldEquiv a hf g).symm (p.x j) (p.x i)).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨j,rfl⟩,map_div₀ (fieldEquiv a hf g).symm (p.x j) (p.x i)⟩

def newChart (i : ι) : TargetBridge.Chart P (algebra a hf g hs i) (preimage f.cont (a.dom i)) :=
  (pulled a hf hs i).change ((pulled a hf hs i).imageIso g (inhabited a hf hs i)).symm

theorem value (i : ι) (m : (preimage f.cont (a.dom i) : Set Y).Nonempty)
    (r : algebra a hf g hs i) :
    g.sheaf.gen m ((newChart a hf g hs i).coord r) = (r : g.E) :=
  (pulled a hf hs i).image_value g (inhabited a hf hs i) r

theorem ratio (i j : ι) :
    (pulled a hf hs i).imageIso g (inhabited a hf hs i) (p.ratioElem i j) =
      (coords a hf g hs p).ratioElem i j := by
  apply Subtype.ext
  apply (fieldEquiv a hf g).injective
  refine (field_coord a hf g hs i (p.ratioElem i j)).trans ?_
  change p.x j / p.x i = fieldEquiv a hf g
    ((fieldEquiv a hf g).symm (p.x j) / (fieldEquiv a hf g).symm (p.x i))
  rw [map_div₀,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

variable [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (h : LocallyFT P)

def cover : g.sheaf.Cover (algebra a hf g hs) where
  dom i := preimage f.cont (a.dom i)
  patch i := asPatch g (newChart a hf g hs i) (value a hf g hs i) h
  onto i := (newChart a hf g hs i).spec.surjective
  covers y := a.covers (f.pt y)

theorem ratio_section (i j : ι) :
    ((cover a hf g hs h).patch i).coord ((coords a hf g hs p).ratioElem i j) =
      f.pull (a.dom i) ((a.patch i).coord (p.ratioElem i j)) := by
  rw [← ratio]
  exact congrArg (pulled a hf hs i).coord
    (((pulled a hf hs i).imageIso g (inhabited a hf hs i)).symm_apply_apply _)

#print axioms fraction
#print axioms coords
#print axioms cover
#print axioms ratio_section
end JointEight
end
