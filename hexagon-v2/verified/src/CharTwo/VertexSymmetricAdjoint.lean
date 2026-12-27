import CharTwo.VertexSymmetricPieces
import CharTwo.DerivedAction
import CharTwo.ActionPullback

/-!
# Rational adjoint action in an arbitrary symmetric algebra

The action has the required formula at every test point. The identities
on slices range over the full linear dual of the Hopf algebra.
-/

namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

namespace AlgebraAction
variable (X : G.AlgebraAction R) (e : R ≃ₐ[K] S)

theorem reexpress_exists : ∃ Y : G.AlgebraAction S, X.Equivariant Y e.toAlgHom := by
  apply X.exists_of_surjective _ e.surjective
  intro u x hx
  have h : x = 0 := e.injective (hx.trans (map_zero e).symm)
  rw [h, map_zero, map_zero]

def reexpress : G.AlgebraAction S := (X.reexpress_exists e).choose

theorem reexpress_equivariant : X.Equivariant (X.reexpress e) e.toAlgHom :=
  (X.reexpress_exists e).choose_spec

theorem reexpress_action (u : G.Dual) (x : R) :
    (X.reexpress e).rep.action u (e x) = e (X.rep.action u x) :=
  Equivariant.on_rep (X.reexpress_equivariant e) u x

end AlgebraAction

namespace Cochains
variable [CharP K 2] [Algebra.FiniteType K A] (U : G.Cochains R)

/-- Rational action of the group, with functions transforming by pullback. -/
def adjoint : G.AlgebraAction R := G.adjoint.reexpress U.fromQ

theorem fromQ_equivariant : G.adjoint.Equivariant U.adjoint U.fromQ.toAlgHom :=
  G.adjoint.reexpress_equivariant U.fromQ

theorem toQ_equivariant : U.adjoint.Equivariant G.adjoint U.toQ.toAlgHom :=
  AlgebraAction.Equivariant.reverse U.fromQ_equivariant

theorem fromQ_action (u : G.Dual) (x : G.Q) :
    U.adjoint.rep.action u (U.fromQ x) = U.fromQ (G.adjoint.rep.action u x) :=
  G.adjoint.reexpress_action U.fromQ u x

theorem adjoint_point (p : R →ₐ[K] S) (g : G.Point S) :
    (U.points S (U.adjoint.point p g)).val = G.adj g (U.points S p).val := by
  rw [points_val, points_val, U.fromQ_equivariant p g, G.adjoint_point]

theorem adjoint_characterization (X : G.AlgebraAction R)
    (hx : ∀ (S : Type) [CommRing S] [Algebra K S] (p : R →ₐ[K] S) (g : G.Point S),
      (U.points S (X.point p g)).val = G.adj g (U.points S p).val) :
    X.ρ = U.adjoint.ρ := by
  have h : ∀ (S : Type) [CommRing S] [Algebra K S] (p : R →ₐ[K] S) (g : G.Point S),
      X.point p g = U.adjoint.point p g := by
    intro S _ _ p g
    apply (U.points S).injective
    exact Subtype.ext ((hx S p g).trans (U.adjoint_point p g).symm)
  apply AlgHom.ext
  intro x
  rw [← X.point_universal, ← U.adjoint.point_universal, h]

theorem D_action (u : G.Dual) (x : R) :
    U.adjoint.rep.action u (U.D.d x) = U.D.d (U.adjoint.rep.action u x) := by
  obtain ⟨p,rfl⟩ := U.fromQ.surjective x
  rw [D_fromQ,fromQ_action,fromQ_action,G.adjoint_action_d,D_fromQ]

theorem D_testMap : Representation.TestMap U.adjoint.rep U.adjoint.rep U.D.d.toLinearMap :=
  (Representation.intertwines_test _ _ _).mp
    ((Bar.FiniteGroup.intertwines_all _ _ _).mpr U.D_action)

theorem adjoint_change (V : G.Cochains S) :
    U.adjoint.Equivariant V.adjoint (U.change V).toAlgHom := by
  intro T _ _ p g
  apply (U.points T).injective
  apply Subtype.ext
  rw [points_change,adjoint_point,adjoint_point,points_change]

theorem initial_action (s : G.Smooth) {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) (u : G.Dual) :
    U.adjoint.rep.action u (U.initial s a ha) =
      U.initial s (G.conjugation.rep.action u a) (G.conjugation_filtered s ha u) :=
  (U.fromQ_action u _).trans (congrArg U.fromQ (G.initial_action s ha u).choose_spec.symm)

theorem adjoint_part (s : G.Smooth) {q : ℕ} {x : R} (hx : x ∈ U.part q) (u : G.Dual) :
    U.adjoint.rep.action u x ∈ U.part q := by
  obtain ⟨p,rfl⟩ := U.fromQ.surjective x
  rw [fromQ_action, fromQ_mem]
  exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp (G.adjoint_graded s
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (U.fromQ_mem.mp hx)) u)

/-- The induced action on the reduction of the restricted cone. -/
def coneAction (s : G.Smooth) : G.AlgebraAction U.D.Cone :=
  (G.coneAction s).reexpress U.fromCone

theorem fromCone_equivariant (s : G.Smooth) :
    (G.coneAction s).Equivariant (U.coneAction s) U.fromCone.toAlgHom :=
  (G.coneAction s).reexpress_equivariant U.fromCone

theorem fromCone_action (s : G.Smooth) (u : G.Dual) (x : G.Cone) :
    (U.coneAction s).rep.action u (U.fromCone x) = U.fromCone ((G.coneAction s).rep.action u x) :=
  (G.coneAction s).reexpress_action U.fromCone u x

theorem restrict_equivariant (s : G.Smooth) :
    U.adjoint.Equivariant (U.coneAction s) U.D.restrict := by
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  obtain ⟨p,rfl⟩ := U.fromQ.surjective x
  rw [← fromCone_restrict,fromCone_action,
    AlgebraAction.Equivariant.on_rep (G.cone_equivariant s),fromCone_restrict,fromQ_action]

theorem cone_point (s : G.Smooth) (p : U.D.Cone →ₐ[K] S) (g : G.Point S) :
    (U.points S (((U.coneAction s).point p g).comp U.D.restrict)).val =
      G.adj g (U.points S (p.comp U.D.restrict)).val := by
  rw [U.restrict_equivariant s p g,U.adjoint_point]

theorem cone_change (s : G.Smooth) (V : G.Cochains S) :
    (U.coneAction s).Equivariant (V.coneAction s) (U.changeChain V).cone.toAlgHom := by
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  obtain ⟨z,rfl⟩ := U.D.restrict_surjective x
  change (V.coneAction s).rep.action u ((U.changeChain V).cone (U.D.restrict z)) =
    (U.changeChain V).cone _
  rw [Local.ChainEquiv.cone_restrict,
    AlgebraAction.Equivariant.on_rep (U.restrict_equivariant s),
    Local.ChainEquiv.cone_restrict, AlgebraAction.Equivariant.on_rep (V.restrict_equivariant s)]
  exact congrArg V.D.restrict (AlgebraAction.Equivariant.on_rep (U.adjoint_change V) u z)

theorem cone_invariants (s : G.Smooth) :
    (U.coneAction s).firstInvariants = (U.coneAction s).lieInvariants :=
  AlgebraAction.first_eq_lie _

variable [Algebra.FiniteType K B] (V : H.Cochains S) (f : G.Hom H)

theorem adjoint_over : U.adjoint.Over V.adjoint f (U.pull V f) := by
  apply AlgebraAction.over_action.mpr
  intro u x
  obtain ⟨p,rfl⟩ := V.fromQ.surjective x
  rw [pull_fromQ,fromQ_action,fromQ_action,pull_fromQ,
    AlgebraAction.over_action.mp f.adjoint_over]

theorem cone_over (s : G.Smooth) (t : H.Smooth) :
    (U.coneAction s).Over (V.coneAction t) f (U.pullCone V f) := by
  apply AlgebraAction.over_action.mpr
  intro u x
  obtain ⟨z,rfl⟩ := V.D.restrict_surjective x
  rw [pull_restrict,AlgebraAction.Equivariant.on_rep (U.restrict_equivariant s),
    AlgebraAction.Equivariant.on_rep (V.restrict_equivariant t),
    pull_restrict, AlgebraAction.over_action.mp (U.adjoint_over V f)]

end Cochains
end
end CharTwo.AffineGroup
