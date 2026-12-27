import PhaseTwo.RepDOpenIso

/-!
# The map E on the represented open orbits

These conditions use the orbit open subschemes of the two affine closures.
An isomorphism is required to agree with E on geometric points without
a separate equivariance hypothesis.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

open CharTwo.OrbitOpen

abbrev lieOpen (red : G.Reductive) (x : Null G) :=
  OrbitOpen.orbit (closureAction red.smooth x.property) (atRep x.property)

abbrev groupOpen (red : G.Reductive) (x : Null G) :=
  OrbitOpen.orbit (groupAction red x) (groupPoint red x)

def OpenOrbitRational (red : G.Reductive) (x : Null G) : Prop :=
  OpenRationalMap (groupAction red x) (groupPoint red x)
    (closureAction red.smooth x.property) (atRep x.property) ∨
  OpenRationalMap (closureAction red.smooth x.property) (atRep x.property)
    (groupAction red x) (groupPoint red x)

def OpenExpIso (red : G.Reductive) (x : Null G) : Prop :=
  ∃ (p : Morphism (lieOpen red x) (groupOpen red x))
    (q : Morphism (groupOpen red x) (lieOpen red x)),
    orbit_inverse p q ∧ orbit_inverse q p ∧
    ∀ (v : (lieOpen red x).obj K) (z : Null G),
      v.val.comp (AstraSprint.Orbit.quotient x.property) = coneEval z.val z.property →
      (p.app v).val.comp (groupRes red x) =
        involutionEval (expPoint red z).val (expPoint red z).property

omit [IsAlgClosed K] in
theorem cone_eval_unique {z w : Null G} (he : coneEval z.val z.property = coneEval w.val w.property) :
    z = w := by
  apply Subtype.ext
  apply G.model.basis.repr.injective
  ext i
  have h := DFunLike.congr_fun he (G.polyD.restrict (MvPolynomial.X i))
  rwa [coneEval_poly,coneEval_poly,G.model.atVector_X,G.model.atVector_X] at h

theorem lie_open_eval (red : G.Reductive) (x : Null G) (g : G.Point K) :
    (g.eval.comp ((closureAction red.smooth x.property).orbitAt (atRep x.property))).comp
        (AstraSprint.Orbit.quotient x.property) =
      coneEval (tr x g).val (tr x g).property := by
  have h := cone_model red.smooth x.property
  apply AlgHom.ext
  intro a
  rw [AlgHom.comp_apply,AlgHom.comp_apply,
    compare_pull (G.separating_of_smooth red.smooth) h.equiv h.base]
  exact pull_apply red x g a

theorem group_open_eval (red : G.Reductive) (x : Null G) (g : G.Point K) :
    (g.eval.comp ((groupAction red x).orbitAt (groupPoint red x))).comp (groupRes red x) =
      atE red (tr x g) := by
  have h := group_model red x
  apply AlgHom.ext
  intro a
  rw [AlgHom.comp_apply,AlgHom.comp_apply,
    compare_pull (G.separating_of_smooth red.smooth) h.equiv h.base]
  exact groupPull_apply red x g a

theorem open_exp_marked (red : G.Reductive) (x : Null G) :
    OpenExpIso red x ↔ MarkedOrbitIso (groupAction red x) (groupPoint red x)
      (closureAction red.smooth x.property) (atRep x.property) := by
  have h := cone_model red.smooth x.property
  constructor
  · rintro ⟨p,q,hp,hq,hm⟩
    refine ⟨p,q,hp,hq,?_⟩
    intro g v hv
    have e := hm v (tr x g) (by rw [hv,lie_open_eval red])
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := (group_model red x).onto a
    exact DFunLike.congr_fun (e.trans (group_open_eval red x g).symm) b
  rintro ⟨p,q,hp,hq,hm⟩
  refine ⟨p,q,hp,hq,?_⟩
  intro v z hz
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K (Coord x.property) := Algebra.FiniteType.of_surjective _ h.onto
  obtain ⟨g,hg⟩ := (OrbitOpen.quotient _ _ red h.inj).geometric v
  have hv : v.val = g.eval.comp ((closureAction red.smooth x.property).orbitAt (atRep x.property)) :=
    (congrArg Subtype.val hg).symm
  rw [hv,lie_open_eval red] at hz
  have e : tr x g = z := cone_eval_unique hz
  rw [hm g v hv,← e]
  exact group_open_eval red x g

end PhaseTwo.Rep
