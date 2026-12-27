import PhaseTwo.RepTowerDescent
import PhaseTwo.SpanLieLine
import PhaseTwo.SpanGroupImage

/-!
# Pointed coordinate isomorphisms for independently selected residual orbit labels
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C E : Type} [Field K] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K E]
    {G : AffineGroup K A} {Q : AffineGroup K B} {N : AffineGroup K C} {M : AffineGroup K E}
    {r s t : ℕ}
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit CharTwo.Extension.Integration
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Span
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (red : G.Reductive) (redQ : Q.Reductive)
    {x : Null G} {z : Null Q} (i : G.Isomorphism Q)
    (hc : IsConj (i.hom.point (expPoint red x).val) (expPoint redQ z).val)

include hc

theorem iso_group_orbit :
    ∃ e : GroupCoord redQ z ≃ₐ[K] GroupCoord red x,
      (∀ b, e (groupRestrict redQ z b) = groupRestrict red x (i.hom.pull b)) ∧
        (groupOne red x).comp e.toAlgHom = groupOne redQ z := by
  apply pointed_equiv _ _ (group_surj red x) (group_surj redQ z) i.hom.pull i.coordinates.surjective
  · intro b
    rw [group_zero,group_zero]
    obtain ⟨g,hg⟩ := isConj_iff.mp hc.symm
    rw [← translate_surj i g]
    apply forall_congr'
    intro t
    rw [← Hom.point_eval,map_mul,map_mul,map_inv,← hg,mul_inv_rev]
    simp only [mul_assoc]
  intro b
  rw [groupOne_apply,groupOne_apply,Hom.counit]

theorem iso_lie_conjugate : ∃ g : Q.Point K, i.hom.tangent x.val = localAd g z.val := by
  have he : (expPoint redQ (lieImage i.hom x)).val = i.hom.point (expPoint red x).val :=
    expPoint_commutes_iso red redQ i.hom i.inv
      (fun b => congrArg (fun f : Q.Hom Q => f.pull b) i.right)
      (fun a => congrArg (fun f : G.Hom G => f.pull a) i.left) x
  obtain ⟨g,hg⟩ := isConj_iff.mp hc.symm
  have hx : lieImage i.hom x = tr z g := by
    apply (expEquiv redQ).injective
    exact Subtype.ext (he.trans (hg.symm.trans (expPoint_equivariant redQ g z).symm))
  exact ⟨g,congrArg Subtype.val hx⟩

theorem iso_lie_orbit :
    ∃ e : Coord z.property ≃ₐ[K] Coord x.property,
      (∀ b, e (lieRestrict z b) = lieRestrict x (i.hom.pullQ b)) ∧
        (lieOrigin red x).comp e.toAlgHom = lieOrigin redQ z := by
  have hs : Function.Surjective i.hom.pullQ := by
    intro a
    refine ⟨i.inv.pullQ a,?_⟩
    rw [← AlgHom.comp_apply,← Hom.pullQ_comp,i.left,Hom.pullQ_id,AlgHom.id_apply]
  have he (v : G.lie) (p : Q.Q) :
      G.model.atVector v (i.hom.pullQ p) = Q.model.atVector (i.hom.tangent v) p :=
    G.model.law.pull_eval Q.model.law i.hom.tangent v p
  apply pointed_equiv _ _ (lie_surj x) (lie_surj z) i.hom.pullQ hs
  · intro b
    rw [lie_zero red,lie_zero redQ]
    obtain ⟨g,hg⟩ := iso_lie_conjugate red redQ i hc
    rw [← translate_surj i g]
    apply forall_congr'
    intro t
    rw [he,Hom.adjoint_map,hg,localAd_mul]
  intro b
  rw [lieOrigin_apply,lieOrigin_apply,he,map_zero]


end PhaseTwo.Rep
