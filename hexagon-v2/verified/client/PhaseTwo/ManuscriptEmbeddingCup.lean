import PhaseTwo.ManuscriptEmbeddingDescent
import PhaseTwo.ManuscriptUnionAll

/-!
# Transport of the splitting to the untwisted cup algebra
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

open CharTwo.AstraSprint.Orbit
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

def cupMap (red : G.Reductive) : Untwist K G.T →ₐ[K] Untwist K G.H :=
  mapU (G.barExt.trans (splitting red)).symm.toAlgHom

omit [IsAlgClosed K] in
theorem cup_bijective (red : G.Reductive) : Function.Bijective (cupMap red) :=
  (Untwist.of K G.H).bijective.comp
    ((G.barExt.trans (splitting red)).symm.bijective.comp (Untwist.of K G.T).symm.bijective)

theorem cup_equivariant (red : G.Reductive) :
    (G.tateUntwist red.smooth).Equivariant (G.cupUntwist red.smooth) (cupMap red) := by
  apply AlgebraAction.equivariant_of_points (G.separating_of_smooth red.smooth)
  intro g x
  let e := G.barExt.trans (splitting red)
  change (G.cupUntwist red.smooth).act g (Untwist.of K G.H (e.symm x.val)) =
    Untwist.of K G.H (e.symm ((G.tateUntwist red.smooth).act g x).val)
  unfold cupUntwist tateUntwist
  rw [AlgebraAction.untwist_act,AlgebraAction.untwist_act]
  apply congrArg (Untwist.of K G.H)
  change G.cupAction.act g (e.symm x.val) = e.symm (G.tateAction.act g x.val)
  obtain ⟨a,ha⟩ := e.surjective x.val
  rw [←ha,e.symm_apply_apply]
  apply e.injective
  rw [e.apply_symm_apply]
  exact ((Equivariant.on_act (splitting_spec red).equivariant.1 g (G.barExt a)).trans
    (congrArg (splitting red) (Equivariant.on_act G.bar_to_ext g a))).symm

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem upper_onto {q : R →ₐ[K] S} (he : X.Equivariant Y q) (hb : Function.Bijective q)
    (F : G.Flag) : ∀ v : Y.upperFixed F, ∃ w : X.upperFixed F, q w.val = v.val := by
  intro v
  obtain ⟨x,hx⟩ := hb.2 v.val
  refine ⟨⟨x,fun g hg => hb.1 ?_⟩,hx⟩
  rw [←he.on_act,hx]
  exact v.property _ hg

theorem cup_charts (red : G.Reductive) (d : F.Data) :
    ∃ C : Untwist K G.H →+ Untwist K G.H, OnCharts d (G.cupUntwist red.smooth) C := by
  obtain ⟨p,_,C,_,h⟩ := lemma8_1 red d
  have ha := (CharTwo.theoremA K).at_group G red
  let := ha.cohomology_ring.finite
  let := ha.tate_ring.finite
  let := ha.cohomology_ring.domain
  let := ha.tate_ring.domain
  let := ha.tate_ring.normal
  let := Algebra.FiniteType.isNoetherianRing K G.H
  let := Algebra.FiniteType.isNoetherianRing K G.T
  let : IsDomain (Untwist K G.H) := inferInstanceAs (IsDomain G.H)
  let : IsNoetherianRing (Untwist K G.H) := inferInstanceAs (IsNoetherianRing G.H)
  let : IsNoetherianRing (Untwist K G.T) := inferInstanceAs (IsNoetherianRing G.T)
  let : IsIntegrallyClosed (Untwist K G.T) := ha.tate_ring.normal
  obtain ⟨V,_,hv⟩ := quotient_charts red (cup_equivariant red) (cup_bijective red).2
    (upper_onto (cup_equivariant red) (cup_bijective red) F) h
  exact ⟨V,hv⟩

end
end PhaseTwo.ManuscriptEmbedding
