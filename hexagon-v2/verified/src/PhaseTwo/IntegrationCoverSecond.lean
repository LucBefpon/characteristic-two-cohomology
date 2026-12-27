import PhaseTwo.IntegrationCoverInvariant

/-! # Evaluation at one gives the second projection of the parameter space -/
namespace PhaseTwo.IntegrationCover
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] LineRing.polynomial_reduced
variable (red : G.Reductive)

def evaluation : G.Involutions →ₐ[K] Coord red :=
  (LineRing.sample (AlgHom.id K (Coord red)) 1).comp (polynomial red)

theorem match_pair : Paired red (projection red) (evaluation red) := by
  have h := (paired red).map (LineRing.sample (AlgHom.id K (Coord red)) 1)
  rw [LineRing.ray_one] at h
  exact h

def quotient : G.FirstExt →ₐ[K] Coord red := (projection red).comp (onCone red)

theorem quotient_group : quotient red = (evaluation red).comp (onGroup red) :=
  AlgHom.ext (match_pair red)

theorem quotient_injective : Function.Injective (quotient red) :=
  (injective red).comp (cone_injective red)

def toFixed : Coord red →+* (G.coneAction red.smooth).firstInvariants :=
  (RootExtension.original K (LineRing.scalars red (AlgHom.id K G.Cone) : Set G.Cone)).codRestrict
    _ (original_fixed red)

def toExt : Coord red →+* G.FirstExt :=
  red.extEvaluation.symm.toRingEquiv.toRingHom.comp (toFixed red)

theorem toExt_apply (z : Coord red) :
    onCone red (toExt red z) =
      RootExtension.original K (LineRing.scalars red (AlgHom.id K G.Cone) : Set G.Cone) z := by
  change (red.extEvaluation (red.extEvaluation.symm (toFixed red z))).val = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem quotient_sq (z : Coord red) : quotient red (toExt red z) = z^2 := by
  rw [quotient,AlgHom.comp_apply,toExt_apply]
  rfl

theorem fixed_inverses : SquareCover.Inverses (quotient red).toRingHom (toExt red) := by
  refine ⟨fun a => quotient_injective red ?_,quotient_sq red⟩
  exact (quotient_sq red _).trans (map_pow _ a 2).symm

def toGroup : Coord red →+* G.Involutions := (onGroup red).toRingHom.comp (toExt red)

theorem evaluation_injective : Function.Injective (evaluation red) := by
  let := (domains red).2
  intro x y e
  apply sq_injective K
  rw [← group_lift red x,← group_lift red y]
  apply congrArg
  apply quotient_injective red
  rw [quotient_group,AlgHom.comp_apply,AlgHom.comp_apply,group_lift,group_lift,
    map_pow,map_pow,e]

theorem evaluation_sq (z : Coord red) : evaluation red (toGroup red z) = z^2 := by
  have h := quotient_sq red z
  rw [quotient_group] at h
  exact h

theorem group_inverses : SquareCover.Inverses (evaluation red).toRingHom (toGroup red) := by
  refine ⟨fun b => evaluation_injective red ?_,evaluation_sq red⟩
  exact (evaluation_sq red _).trans (map_pow _ b 2).symm

theorem on_cone (a : G.Cone) : toExt red (projection red a) = fromCone red a := by
  apply quotient_injective red
  rw [quotient_sq,quotient,AlgHom.comp_apply,cone_lift,map_pow]

theorem on_group (a : G.Involutions) : toExt red (evaluation red a) = fromGroup red a := by
  apply quotient_injective red
  rw [quotient_sq,quotient_group,AlgHom.comp_apply,group_lift,map_pow]

end
end PhaseTwo.IntegrationCover
