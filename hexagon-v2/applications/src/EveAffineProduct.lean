import EveAffineRealize
import TargetBridgeOpenProduct

/-!
Extend the affine universal property of Binary to any charted source.
In particular the tensor open has an actual comparison into the specified
ambient product. No chart is required on that product.
-/
namespace TargetBridge
open TopologicalSpace LRS CharTwo CharTwo.OrbitOpen QuotAtlas
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K Z Y D E : Type} [Field K] [TopologicalSpace Z] [TopologicalSpace Y]
    [TopologicalSpace D] [TopologicalSpace E] {L : LRS K Z} {P : LRS K Y}
    {Q : LRS K E} {M : LRS K D}

namespace Binary
variable (b : Binary P Q M) (hL : HasCharts L)

include hL in
/-- Equality of both projections determines an arrow from a charted source. -/
theorem ext_of_charts {u v : Hom L M} (hl : b.fst.comp u = b.fst.comp v)
    (hr : b.snd.comp u = b.snd.comp v) : u = v := by
  apply hL.hom_ext
  intro S _ _ t
  exact b.ext (congrArg (fun w => Hom.comp w t) hl) (congrArg (fun w => Hom.comp w t) hr)

include hL in
theorem universal_of_charts (l : Hom L P) (r : Hom L Q) :
    ∃! k : Hom L M, b.fst.comp k = l ∧ b.snd.comp k = r := by
  let F : AffineTests L M := {
    app t := b.pair (l.comp t) (r.comp t)
    natural t v := (b.natural (l.comp t) (r.comp t) v).symm }
  obtain ⟨k,hk,_⟩ := F.realize hL
  have left : b.fst.comp k = l := by
    apply hL.hom_ext
    intro S _ _ t
    exact (congrArg (Hom.comp b.fst) (hk t)).trans (b.left _ _)
  have right : b.snd.comp k = r := by
    apply hL.hom_ext
    intro S _ _ t
    exact (congrArg (Hom.comp b.snd) (hk t)).trans (b.right _ _)
  refine ⟨k,⟨left,right⟩,?_⟩
  rintro v ⟨hl,hr⟩
  exact b.ext_of_charts hL (hl.trans left.symm) (hr.trans right.symm)

/-- Pairing of actual arrows with a common locally affine source. -/
def lift (l : Hom L P) (r : Hom L Q) : Hom L M :=
  (b.universal_of_charts hL l r).choose

theorem lift_spec (l : Hom L P) (r : Hom L Q) :
    b.fst.comp (b.lift hL l r) = l ∧ b.snd.comp (b.lift hL l r) = r :=
  (b.universal_of_charts hL l r).choose_spec.1

theorem lift_test {S : Type} [CommRing S] [Algebra K S]
    (l : Hom L P) (r : Hom L Q) (t : Hom (Spec K S) L) :
    (b.lift hL l r).comp t = b.pair (l.comp t) (r.comp t) := by
  obtain ⟨hl,hr⟩ := b.lift_spec hL l r
  exact b.ext ((congrArg (fun w => Hom.comp w t) hl).trans (b.left _ _).symm)
    ((congrArg (fun w => Hom.comp w t) hr).trans (b.right _ _).symm)

end Binary

namespace OpenProduct

variable {R A S : Type} [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] (G : AffineGroup K A) {U : Set R}
    (b : Binary P (Spec K A) M) (i : Hom (openSpec K (zariski U)) P)

/-- The comparison induced by i and the identity on the group. -/
def comparison : Hom (openSpec K (zariski (overGroup G U))) M :=
  b.lift (openSpec.hasCharts K _) (i.comp (fst G U)) (snd G U)

theorem comparison_spec :
    b.fst.comp (comparison G b i) = i.comp (fst G U) ∧
    b.snd.comp (comparison G b i) = snd G U :=
  b.lift_spec _ _ _

theorem comparison_unique {k : Hom (openSpec K (zariski (overGroup G U))) M}
    (hl : b.fst.comp k = i.comp (fst G U)) (hr : b.snd.comp k = snd G U) :
    k = comparison G b i := by
  obtain ⟨l,r⟩ := comparison_spec G b i
  exact b.ext_of_charts (openSpec.hasCharts K _) (hl.trans l.symm) (hr.trans r.symm)

theorem comparison_pack (p : Test K U S) (g : G.Point S) :
    (comparison G b i).comp (asMap (pack p g)) =
      b.pair (i.comp (asMap p)) (Spec.map g.eval) := by
  unfold comparison
  rw [Binary.lift_test]
  change b.pair (i.comp ((fst G U).comp (asMap (pack p g))))
    ((snd G U).comp (asMap (pack p g))) = _
  rw [fst_pack,snd_pack]

/-- The square with i and the first projections is cartesian when tested
on any charted source. No assertion about all LRS sources is necessary. -/
theorem comparison_pullback (hL : HasCharts L)
    (w : Hom L (openSpec K (zariski U))) (v : Hom L M) (e : i.comp w = b.fst.comp v) :
    ∃! t : Hom L (openSpec K (zariski (overGroup G U))),
      (fst G U).comp t = w ∧ (comparison G b i).comp t = v := by
  let d := product G U
  obtain ⟨t,⟨hl,hr⟩,unique⟩ := d.universal_of_charts hL w (b.snd.comp v)
  obtain ⟨l,r⟩ := comparison_spec G b i
  refine ⟨t,⟨hl,?_⟩,?_⟩
  · apply b.ext_of_charts hL
    · exact (congrArg (fun u => Hom.comp u t) l).trans
        ((congrArg (Hom.comp i) hl).trans e)
    · exact (congrArg (fun u => Hom.comp u t) r).trans hr
  rintro k ⟨hk,hv⟩
  exact unique k ⟨hk,(congrArg (fun u => Hom.comp u k) r.symm).trans
    (congrArg (Hom.comp b.snd) hv)⟩

#print axioms Binary.universal_of_charts
#print axioms Binary.lift_test
#print axioms comparison
#print axioms comparison_spec
#print axioms comparison_unique
#print axioms comparison_pack
#print axioms comparison_pullback

end OpenProduct
end
end TargetBridge
