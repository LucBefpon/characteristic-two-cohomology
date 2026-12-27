import JointEightOverlaps
import ProjBridgeGlobal
import ProjBridgeDiagonal
import ProjBridgeLocusSheaf

/-! The projective argument uses the compact-case consequence on the
*original* target.  It requires no immersion or group action on the
projective presentation, and no chosen atlas on that presentation as input
when a homogeneous prime is used. -/
noncomputable section
namespace JointEight
open TargetBridge TargetBridge.LRS ProjBridge Char2Atlas
attribute [local instance] fraction ProjectiveIdeal.fraction ProjectiveSpace.nonempty
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option synthInstance.maxHeartbeats 150000

variable {K Y : Type} [Field K] [CharP K 2] [IsAlgClosed K] [TopologicalSpace Y]
    {P : LRS K Y} [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)]
    (g : Generic P) (h : LocallyFT P)
    (extra : CompactSpace Y → GlobalSections g.sheaf.stalks)

include h extra in
theorem global_of_model {E Z ι : Type} [Field E] [Algebra K E] [TopologicalSpace Z]
    [Finite ι] [Nonempty ι] {S : GivenSheaf K E Z} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : S.Cover T) (p : Coordinates T) (ho : p.Overlaps a)
    {f : Hom P (model a)} (hf : f.IsOpenImmersion) (hs : Function.Surjective f.pt) :
    GloballyFRegular g.sheaf := by
  let q := coords a hf g hs p
  let b := cover a hf g hs h
  let := local_of_cover b.charts b.cover
  have hb : q.Overlaps b := overlaps a hf g hs p ho h
  exact q.global b (q.separated b hb) (extra (Coordinates.compact b))

include h extra in
/-- Here J is the relevant homogeneous prime of the given closed integral
locus. The identification with that locus is just a surjective open
immersion of locally ringed spaces over K. -/
theorem global_of_locus {ι : Type} [Finite ι] (J : ProjectiveSpace ι K) (k : J.Active)
    {f : Hom P (model (J.cover k))} (hf : f.IsOpenImmersion) (hs : Function.Surjective f.pt) :
    GloballyFRegular g.sheaf :=
  global_of_model g h extra (J.cover k) (J.reduced.coordinates k) (J.overlaps k) hf hs

#print axioms global_of_model
#print axioms global_of_locus
end JointEight
end
