import CharTwo.RationalPullback

/-!
# Intrinsic actions and natural equivariance in the three squares

On each invariant algebra the inclusion determines the action. On the
associated graded it is determined by the action on filtered classes.
The induced actions have no dependence on any choices of equivalences.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open AlgebraAction

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B}

theorem AlgebraAction.equal_of_coaction {X Y : G.AlgebraAction C} (h : X.ρ = Y.ρ) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

theorem AlgebraAction.equal_of_inclusion {X : G.AlgebraAction C} {U V : G.AlgebraAction X.firstInvariants}
    (hu : U.Equivariant X X.firstInvariants.val) (hv : V.Equivariant X X.firstInvariants.val) :
    U = V := by
  apply equal_of_coaction
  apply AlgHom.ext
  intro x
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  let u := Dual.ofLin G v
  change U.rep.action u x = V.rep.action u x
  exact Subtype.ext ((Equivariant.on_rep hu u x).symm.trans (Equivariant.on_rep hv u x))

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

structure ComparisonActions (G : AffineGroup K A) (s : G.Smooth) where
  cone : G.AlgebraAction (G.coneAction s).firstInvariants
  involution : G.AlgebraAction (G.involutionAction s).firstInvariants
  graded : G.AlgebraAction G.GrT
  cone_val : cone.Equivariant (G.coneAction s) (G.coneAction s).firstInvariants.val
  involution_val : involution.Equivariant (G.involutionAction s) (G.involutionAction s).firstInvariants.val
  induced : G.InducedGrAction graded

namespace ComparisonActions
variable {s : G.Smooth} {t : H.Smooth}

instance : Subsingleton (G.ComparisonActions s) where
  allEq := by
    rintro ⟨X,Y,Z,hx,hy,hz⟩ ⟨U,V,W,hu,hv,hw⟩
    have ex := equal_of_inclusion hx hu
    have ey := equal_of_inclusion hy hv
    have ez := equal_of_coaction (hz.unique hw)
    subst_vars
    rfl

structure Compatible (X : G.ComparisonActions s) (e : G.DerivedMaps s) : Prop where
  cup : RationalIso G.extAction X.cone e.cup
  tate : RationalIso G.tateAction X.involution e.tate
  symbol : RationalIso X.graded G.extAction e.symbol

theorem realize (e : G.DerivedMaps s) (p : e.Properties) :
    ∃! X : G.ComparisonActions s, X.Compatible e := by
  obtain ⟨Y,hy,cy⟩ := p.cup_rational
  obtain ⟨Z,hz,cz⟩ := p.tate_rational
  obtain ⟨W,hw,cw⟩ := p.symbol_rational
  exact ⟨⟨Y,Z,W,hy,hz,hw⟩,⟨cy,cz,cw⟩,fun _ _ => Subsingleton.elim _ _⟩

variable (X : G.ComparisonActions s) (Y : H.ComparisonActions t) (f : G.Hom H)

theorem cone_over : X.cone.Over Y.cone f (f.pullNFirst s t) := by
  apply over_action.mpr
  intro u x
  apply Subtype.ext
  exact ((Equivariant.on_rep X.cone_val u _).symm.trans
    (over_action.mp (f.cone_over s t) u x.val)).trans
      (congrArg f.pullN (Equivariant.on_rep Y.cone_val (f.dual u) x))

theorem involution_over : X.involution.Over Y.involution f (f.pullIFirst s t) := by
  apply over_action.mpr
  intro u x
  apply Subtype.ext
  exact ((Equivariant.on_rep X.involution_val u _).symm.trans
    (over_action.mp (f.involution_over s t) u x.val)).trans
      (congrArg f.pullI (Equivariant.on_rep Y.involution_val (f.dual u) x))

/-- All five vertices and all three arrows of the comparison
diagram are functorial in the acting group. -/
structure Natural (e : G.DerivedMaps s) (d : H.DerivedMaps t) : Prop where
  left : X.Compatible e
  right : Y.Compatible d
  squares : DerivedNatural f e d
  ext : G.extAction.Over H.extAction f f.pullExt
  tate : G.tateAction.Over H.tateAction f f.pullT
  graded : X.graded.Over Y.graded f f.pullGrT
  cone : X.cone.Over Y.cone f (f.pullNFirst s t)
  involution : X.involution.Over Y.involution f (f.pullIFirst s t)

end ComparisonActions

namespace Reductive
variable (h : G.Reductive) (k : H.Reductive)

def comparisonActions : G.ComparisonActions h.smooth :=
  (ComparisonActions.realize h.maps (h.properties h.maps)).choose

theorem compatible (e : G.DerivedMaps h.smooth) (X : G.ComparisonActions h.smooth) :
    X.Compatible e := by
  obtain ⟨Z,hz,_⟩ := ComparisonActions.realize e (h.properties e)
  exact Subsingleton.elim Z X ▸ hz

theorem rational_natural (f : G.Hom H) (e : G.DerivedMaps h.smooth) (d : H.DerivedMaps k.smooth) :
    h.comparisonActions.Natural k.comparisonActions f e d :=
  ⟨h.compatible _ _,k.compatible _ _,derivedNatural h k f e d,f.ext_over,f.tate_over,
    f.graded_over h.comparisonActions.induced k.comparisonActions.induced,
    h.comparisonActions.cone_over _ f,h.comparisonActions.involution_over _ f⟩

end Reductive
end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.Reductive.rational_natural

