import PhaseTwo.ManuscriptEarlyElevenCoordinates
import CharTwo.RationalPullback

/-! # Weight classes in actual Ext under the torus -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension2C.ParabolicNonzeroWeights CharTwo.Extension2C.ParabolicWeylLift
open MvPolynomial

theorem full_weight (hp : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {q : ℕ} {x : G.FirstExt}
    (hx : fullModelEquivH p hp ht x ∈ Hqw p hp ht (signedRoots_isClosedRootSet d) q a)
    (t : TorusPoints K F.rank) :
    G.extAction.act (F.T.τ t) x = (character a t : K) • x := by
  obtain ⟨z,hz,he⟩ := (subD p hp ht (signedRoots_isClosedRootSet d)).mem_piece.mp hx
  let v : G.polyD.cycles := ⟨(fullModelEquivQ p hp ht).symm z.val, by
    change G.polyD.d _ = 0
    apply (fullModelEquivQ p hp ht).injective
    rw [← fullModelEquivQ_d,AlgEquiv.apply_symm_apply,map_zero]
    exact (subD p hp ht (signedRoots_isClosedRootSet d)).d_cycle z⟩
  have hq : fullModelEquivQ p hp ht v.val ∈ weightPart F d.signedRoots a := by
    rw [show v.val = _ from rfl,AlgEquiv.apply_symm_apply]
    exact hz.2
  have hm : G.cycleAction.act (F.T.τ t) v = (character a t : K) • v := by
    apply Subtype.ext
    change G.polyD.cycles.val (G.cycleAction.act _ _) = (character a t : K) • v.val
    rw [← AlgebraAction.Equivariant.on_act G.cycle_equivariant]
    exact adjoint_of_weight hp ht hq t
  have hx' : G.barExt.toAlgHom (G.cupClass v) = x :=
    ((fullModelEquivH p hp ht).symm_apply_eq.mpr he)
  rw [← hx',AlgebraAction.Equivariant.on_act G.bar_to_ext,
    AlgebraAction.Equivariant.on_act G.cup_equivariant,hm,map_smul,map_smul]

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} {ι : P.Hom G}

/-- Genuine weights on the derived algebra via the preimage of the chosen torus.
The lower Borel containment supplies preimages at every torus point. -/
def weight (ι : P.Hom G) (F : G.Flag) (a : F.P) (y : P.FirstExt) : Prop :=
  ∀ (t : TorusPoints K F.rank) (g : P.Point K), ι.point g = F.T.τ t →
    P.extAction.act g y = (character a t : K) • y

theorem pull_weight (ι : P.Hom G) (hp : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {q : ℕ} {x : G.FirstExt}
    (hx : fullModelEquivH p hp ht x ∈ Hqw p hp ht (signedRoots_isClosedRootSet d) q a) :
    weight ι F a (ι.pullExt x) := by
  intro t g hg
  have hu : P.extAction.act g (ι.pullExt x) = ι.pullExt (G.extAction.act (ι.point g) x) := by
    rw [AlgebraAction.act_apply,AlgebraAction.act_apply]
    exact AlgebraAction.over_action.mp ι.ext_over (Dual.ofLin P g.eval.toLinearMap) x
  rw [hu,hg,full_weight hp ht hx t,map_smul]

end
end PhaseTwo.Manuscript.Parabolic
