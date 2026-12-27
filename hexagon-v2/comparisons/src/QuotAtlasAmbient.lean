import QuotAtlasLocus
import QuotAtlasDense
import PhaseTwo.ManuscriptEmbeddingCup

/-! Both ambient algebras M_V with their actual invariant evaluation,
including the commutative squares of restrictions. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo PhaseTwo.Orbit
open PhaseTwo.ManuscriptEmbedding (cupMap cup_bijective cup_equivariant)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A}

def untwistIso (e : B ≃ₐ[K] C) : Untwist K B ≃ₐ[K] Untwist K C :=
  AlgEquiv.ofBijective (Untwist.extend e.toAlgHom)
    ((Untwist.of K C).bijective.comp (e.bijective.comp (Untwist.of K B).symm.bijective))

def involutionV (red : G.Reductive) :
    Untwist K G.T ≃ₐ[K] Untwist K (G.involutionAction red.smooth).firstInvariants :=
  untwistIso red.tateEvaluation

def cupV (red : G.Reductive) :
    Untwist K G.H ≃ₐ[K] Untwist K (G.coneAction red.smooth).firstInvariants :=
  untwistIso (AlgEquiv.ofBijective (G.evalHFirst red.smooth)
    ((theoremAFields K).at_group G red).cohomology.bijective)

def coneV (red : G.Reductive) :
    Untwist K G.T ≃ₐ[K] Untwist K (G.coneAction red.smooth).firstInvariants :=
  (AlgEquiv.ofBijective (cupMap red) (cup_bijective red)).trans (cupV red)

variable [IsAlgClosed K]

theorem involutionV_equivariant (red : G.Reductive) :
    (G.tateUntwist red.smooth).Equivariant (firstUntwist (G.involutionAction red.smooth)
      red.smooth) (involutionV red).toAlgHom :=
  map_untwist red.smooth (k := red.tateEvaluation.toAlgHom)
    (G.tate_factors red.smooth) (G.evalT_rational red.smooth)

theorem cupV_equivariant (red : G.Reductive) :
    (G.cupUntwist red.smooth).Equivariant (firstUntwist (G.coneAction red.smooth)
      red.smooth) (cupV red).toAlgHom :=
  map_untwist red.smooth (k := G.evalHFirst red.smooth)
    (G.cup_factors red.smooth) (G.evalH_rational red.smooth)

theorem coneV_equivariant (red : G.Reductive) :
    (G.tateUntwist red.smooth).Equivariant (firstUntwist (G.coneAction red.smooth)
      red.smooth) (coneV red).toAlgHom := by
  apply AlgebraAction.equivariant_of_points (G.separating_of_smooth red.smooth)
  intro g a
  change (firstUntwist (G.coneAction red.smooth) red.smooth).act g ((cupV red).toAlgHom (cupMap red a)) =
    (cupV red).toAlgHom (cupMap red ((G.tateUntwist red.smooth).act g a))
  rw [Equivariant.on_act (cupV_equivariant red),Equivariant.on_act (cup_equivariant red)]

omit [IsAlgClosed K] in
theorem coneV_apply (red : G.Reductive) (v : Untwist K G.T) :
    (coneV red v).val = red.extEvaluation ((splitting red).symm v.val) := by
  change G.evalHFirst red.smooth (G.barExt.symm ((splitting red).symm v.val)) = _
  rw [←red.extEvaluation_bar,AlgEquiv.apply_symm_apply]

theorem dense_pull (red : G.Reductive) {t : G.Point K} (ht : t^2 = 1) :
    (firstRoot red (G.involutionAction red.smooth) (involutionEval t ht)).comp
      (involutionV red).toAlgHom = tateRoot red ht := by
  let := red.domain
  let := G.coordinate_char
  apply AlgHom.ext
  intro v
  apply frobenius_inj A 2
  change (firstRoot red (G.involutionAction red.smooth) (involutionEval t ht) (involutionV red v))^2 = (tateRoot red ht v)^2
  rw [firstRoot,tateRoot,orbitRoot_sq,orbitRoot_sq]
  rfl

theorem ambient_pull (red : G.Reductive) (x : Null G) :
    (firstRoot red (G.involutionAction red.smooth) (atE red x)).comp
      (involutionV red).toAlgHom =
    (firstRoot red (G.coneAction red.smooth) (coneEval x.val x.property)).comp
      (coneV red).toAlgHom := by
  let := red.domain
  let := G.coordinate_char
  apply AlgHom.ext
  intro v
  apply frobenius_inj A 2
  change (firstRoot red (G.involutionAction red.smooth) (atE red x) (involutionV red v))^2 = (firstRoot red (G.coneAction red.smooth) (coneEval x.val x.property) (coneV red v))^2
  rw [firstRoot,firstRoot,orbitRoot_sq,orbitRoot_sq]
  change groupPull red x (red.tateEvaluation v.val).val = pull red x (coneV red v).val.val
  rw [coneV_apply,←pull_pair,AlgEquiv.apply_symm_apply]

theorem restriction_lie (red : G.Reductive) (x : Null G) :
    (restrictionM (cone_model red.smooth x.property).equiv).comp (coneV red).toAlgHom =
      (lieU red x).comp (cupMap red) := rfl

theorem restriction_group (red : G.Reductive) (x : Null G) :
    (restrictionM (group_model red x).equiv).comp (involutionV red).toAlgHom =
      (groupU red x).comp (cupMap red) := by
  apply AlgHom.ext
  intro v
  apply (Untwist.of K _).symm.injective
  apply Subtype.ext
  let e := G.barExt.trans (splitting red)
  change groupRes red x (red.tateEvaluation v.val).val =
    groupRes red x (G.evalT (e (e.symm v.val)))
  rw [AlgEquiv.apply_symm_apply]
  rfl

#print axioms involutionV_equivariant
#print axioms coneV_equivariant
#print axioms dense_pull
#print axioms ambient_pull
#print axioms restriction_lie
#print axioms restriction_group

end
end QuotAtlas
