import CharTwo.SymbolSchemeEmbedding

/-!
# Correspondence of the charts with closed embeddings on all algebras

Every original chart extends uniquely to a natural split torus map
and recovers the same subgroup over every test algebra. Conversely
the chart derived from a closed embedding extends to that embedding.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {r : ℕ}

namespace SplitMap
variable [Infinite K]

theorem laurent_ext {x y : Laurent K r} (h : ∀ t : TorusPoints K r,
    eval K t x = eval K t y) : x = y := by
  apply sub_eq_zero.mp
  have he (t : TorusPoints K r) : eval K t (x-y) = 0 := by rw [map_sub,h,sub_self]
  generalize x-y = z at *
  have hc (t : TorusPoints K r) :
      ∑ i ∈ z.coeff.support, (Lattice.character i t : K) • z.coeff i =
        ∑ i ∈ z.coeff.support, (Lattice.character i t : K) • (0 : K) := by
    specialize he t
    rw [eval,AddMonoidAlgebra.lift_apply,Finsupp.sum] at he
    rw [show ∑ i ∈ z.coeff.support, (Lattice.character i t : K) • (0 : K) = 0 by simp,← he]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  apply AddMonoidAlgebra.ext
  rw [AddMonoidAlgebra.coeff_zero]
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ z.coeff.support
  · exact Lattice.coefficient_eq z.coeff.support z.coeff (fun _ => 0) hc i hi
  exact Finsupp.notMem_support_iff.mp hi

theorem hom_ext {f g : G.SplitMap r} (h : ∀ t, f.hom K t = g.hom K t)
    (S : Type) [CommRing S] [Algebra K S] (t : Fin r → Sˣ) : f.hom S t = g.hom S t := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  have he : f.pull a = g.pull a := laurent_ext fun t => by
    rw [←f.hom_eval,←g.hom_eval,h]
  rw [f.hom_eval,g.hom_eval,he]

theorem ext {f g : G.SplitMap r} (h : ∀ t, f.hom K t = g.hom K t) : f = g := by
  have e : f.hom = g.hom := funext fun S => funext fun _ => funext fun _ =>
    MonoidHom.ext (hom_ext h S)
  cases f
  cases g
  cases e
  rfl

end SplitMap

namespace Torus
variable [Infinite K] (T : G.Torus r)

def splitMap : G.SplitMap r where
  hom S _ _ := (Hull.incl T.τ.range).point.comp (T.chartEquiv S).symm.toMonoidHom
  natural := by
    intro S R _ _ _ _ p x
    have h : Point.extend p ((T.chartEquiv S).symm x) =
        (T.chartEquiv R).symm (fun i => Units.map p.toRingHom.toMonoidHom (x i)) := by
      apply (T.chartEquiv R).injective
      rw [MulEquiv.apply_symm_apply]
      funext i
      refine (T.chartOn_natural _ p i).trans ?_
      exact congrArg (fun t => Units.map p.toRingHom.toMonoidHom (t i))
        ((T.chartEquiv S).apply_symm_apply x)
    exact congrArg (Hull.incl T.τ.range).point h

theorem splitMap_ground : T.splitMap.hom K = T.τ := MonoidHom.ext T.chartEquiv_ground

theorem splitMap_range (S : Type) [CommRing S] [Algebra K S] :
    (T.splitMap.hom S).range = ((Hull.incl T.τ.range).point (R := S)).range := by
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨u,rfl⟩
  exact ⟨(T.chartEquiv S) u,congrArg (Hull.incl T.τ.range).point
    ((T.chartEquiv S).symm_apply_apply u)⟩

theorem splitMap_closed : T.splitMap.ClosedImmersion := by
  refine ⟨fun S _ _ => (Hull.point_inj T.τ.range).comp (T.chartEquiv S).symm.injective,
    Hull.ideal T.τ.range, fun S _ _ x => ?_⟩
  rw [T.splitMap_range,Hull.points]
  rfl

theorem recover_chart : T.splitMap_closed.torus = T := by
  have e := T.splitMap_closed.torus_ground.trans T.splitMap_ground
  exact (show ∀ X Y : G.Torus r, X.τ = Y.τ → X = Y by
    rintro ⟨x,_,_,_⟩ ⟨y,_,_,_⟩ he
    change x = y at he
    subst y
    rfl) _ _ e

end Torus

namespace SplitMap.ClosedImmersion
variable [Infinite K] {f : G.SplitMap r} (h : f.ClosedImmersion)

theorem recover : h.torus.splitMap = f :=
  SplitMap.ext (fun t => DFunLike.congr_fun h.torus.splitMap_ground t)

theorem chart (t : Fin r → Sˣ) :
    (Hull.incl h.torus.τ.range).point ((h.torus.chartEquiv S).symm t) = f.hom S t :=
  congrArg (fun m : G.SplitMap r => m.hom S t) h.recover

include h in
theorem range (S : Type) [CommRing S] [Algebra K S] :
    (f.hom S).range = ((Hull.incl (f.hom K).range).point (R := S)).range := by
  have he := h.torus.splitMap_range S
  rw [h.recover,h.torus_ground] at he
  exact he

end SplitMap.ClosedImmersion
end
end CharTwo.AffineGroup
