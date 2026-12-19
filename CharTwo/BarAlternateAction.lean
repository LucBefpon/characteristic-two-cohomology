import CharTwo.BarAlternateFirst
import CharTwo.DerivedAction

/-!
# Restriction and rational conjugation on any first-kernel resolution

The pullback criterion applies to every graded comparison of the
restricted and target injective resolutions. Conjugation is tested
on arbitrary test algebras by the same normalized cochains as the
action on the original derived model.
-/

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Bar.Alternate Bar.Resolution
open Bar.Yoneda Bar.Yoneda.Extension

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (G : AffineGroup K A) {J : AffineGroup K B}
    (R S : Bar.Alternate.Model G.aug) {p q : ℕ}
attribute [local instance] finite_first finite_dist

namespace Hom
variable {G} (f : G.Hom J) (T : Bar.Alternate.Model J.aug)

def pullAlternate : T.Ext →ₐ[K] R.Ext := Pullback.derivedMap f.first T R

theorem pullAlternate_ext (x : J.FirstExt) :
    f.pullAlternate R T (J.alternateExt T x) = G.alternateExt R (f.pullExt x) :=
  Restriction.transport_derived f.first.dual T R f.first.dual_aug x

theorem pullAlternate_grade {x : T.Ext} (hx : x ∈ T.grade q) :
    f.pullAlternate R T x ∈ R.grade q :=
  Pullback.derivedMap_grade f.first T R hx

theorem pullAlternate_iff {t : T.space →ₗ[K] R.space} (ht : Pullback.IsComparison f.first T R t)
    {V : T.cycles} {D : R.cycles} (hV : T.Raises T V.val q) (hD : R.Raises R D.val q) :
    f.pullAlternate R T (T.cls V) = R.cls D ↔
      Pullback.Homotopy f.first T R q (t.comp (V.val.restrictScalars K))
        ((D.val.restrictScalars K).comp t) :=
  Pullback.derivedMap_iff f.first T R ht hV hD

theorem pullAlternate_sequence (x : Extension J.aug q) :
    f.pullAlternate R T (T.fromHom _ (J.alternateExtension T _ x.project)) =
      R.fromHom _ (G.alternateExtension R _
        (x.restrict f.first.dual f.first.dual_aug).project) :=
  (congrArg (f.pullAlternate R T) (J.alternateExtension_apply T _)).trans
    ((f.pullAlternate_ext R T _).trans ((congrArg (G.alternateExt R)
      (f.pullExt_sequence x)).trans (G.alternateExtension_apply R _).symm))

end Hom

/-- Commutativity follows from the canonical comparison. This instance
is local so that general noncommutative module categories are unaffected. -/
@[instance_reducible] def alternateCommRing : CommRing R.Ext where
  __ := (inferInstance : Ring R.Ext)
  mul_comm x y := (G.alternateExt R).symm.injective (by
    rw [map_mul,map_mul]; exact _root_.mul_comm _ _)

attribute [local instance] alternateCommRing

theorem alternateAction_exists :
    ∃ X : G.AlgebraAction R.Ext, X.Equivariant G.extAction (G.alternateExt R).symm.toAlgHom :=
  AlgebraAction.exists_of_injective _ _ (G.alternateExt R).symm.injective
    (fun _ _ => (G.alternateExt R).symm.surjective _)

def alternateAction : G.AlgebraAction R.Ext := (G.alternateAction_exists R).choose

theorem alternateAction_rational :
    RationalIso G.extAction (G.alternateAction R) (G.alternateExt R) :=
  ⟨AlgebraAction.Equivariant.reverse (e := (G.alternateExt R).symm)
    (G.alternateAction_exists R).choose_spec,(G.alternateAction_exists R).choose_spec⟩

theorem alternateAction_rep (u : G.Dual) (x : G.FirstExt) :
    (G.alternateAction R).rep.action u (G.alternateExt R x) =
      G.alternateExt R (G.extAction.rep.action u x) :=
  AlgebraAction.Equivariant.on_rep (G.alternateAction_rational R).forward u x

theorem alternateAction_test {ι C : Type} [Fintype ι] (b : Module.Basis ι K G.Aug)
    [CommRing C] [Algebra K C] (g : G.Point C) (u : C →ₗ[K] K) (z : Bar.cycles K G.Aug) :
    (G.alternateAction R).rep.action (Dual.ofLin G (u.comp g.eval.toLinearMap))
      (G.alternateBar R (Bar.cls K G.Aug z)) =
        G.alternateBar R (Bar.cls K G.Aug (G.barTestCycle b g u z)) :=
  (G.alternateAction_rep R _ (G.barExt (Bar.cls K G.Aug z))).trans
    (congrArg (G.alternateExt R) (G.ext_action_test b g u z))

theorem alternateAction_field (g : G.Point K) :
    (G.alternateAction R).act g = (conjugate g).pullAlternate R R := by
  apply AlgHom.ext
  intro y
  obtain ⟨x,rfl⟩ := (G.alternateExt R).surjective y
  exact (AlgebraAction.Equivariant.on_act (G.alternateAction_rational R).forward g x).trans
    ((congrArg (G.alternateExt R) (DFunLike.congr_fun (G.ext_action_field g) x)).trans
      ((conjugate g).pullAlternate_ext R R x).symm)

theorem alternateAction_iff (g : G.Point K) {t : R.space →ₗ[K] R.space}
    (ht : Pullback.IsComparison (conjugate g).first R R t)
    {V D : R.cycles} (hV : R.Raises R V.val q) (hD : R.Raises R D.val q) :
    (G.alternateAction R).act g (R.cls V) = R.cls D ↔
      Pullback.Homotopy (conjugate g).first R R q (t.comp (V.val.restrictScalars K))
        ((D.val.restrictScalars K).comp t) := by
  rw [G.alternateAction_field]
  exact (conjugate g).pullAlternate_iff R R ht hV hD

theorem alternateAction_independent : RationalIso (G.alternateAction R)
    (G.alternateAction S) (R.equiv S) := by
  apply rationalIso_of_equivariant
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  obtain ⟨y,rfl⟩ := (G.alternateExt R).surjective x
  have h (z : G.FirstExt) : R.equiv S (G.alternateExt R z) = G.alternateExt S z :=
    DFunLike.congr_fun (G.alternateExt_trans R S) z
  change (G.alternateAction S).rep.action u (R.equiv S (G.alternateExt R y)) =
    R.equiv S ((G.alternateAction R).rep.action u (G.alternateExt R y))
  exact (congrArg ((G.alternateAction S).rep.action u) (h y)).trans
    ((G.alternateAction_rep S u y).trans
    ((congrArg (R.equiv S) (G.alternateAction_rep R u y)).trans (h _)).symm)

end
end CharTwo.AffineGroup
