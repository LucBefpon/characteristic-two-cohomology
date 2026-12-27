import PhaseTwo.IntegrationCoverCoaction

/-! # The action laws from universal reduced test algebras -/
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
open Algebra.TensorProduct CharTwo.AffineGroup.AlgebraAction
open NormalField

theorem one (p : Coord red →ₐ[K] R) :
    actValue (rho red) p (1 : G.Point R) = p := by
  let := domain red
  have e : actValue (rho red) (AlgHom.id K (Coord red)) (1 : G.Point (Coord red)) =
      AlgHom.id K (Coord red) := by
    apply unique red
    rw [value_projection,point_one]
  have h := congrArg (fun w => p.comp w) e
  change p.comp (actValue _ _ _) = p.comp (AlgHom.id K _) at h
  rw [act_value_extend,map_one,AlgHom.comp_id] at h
  exact h

theorem mul_reduced [IsReduced R] (p : Coord red →ₐ[K] R) (g h : G.Point R) :
    actValue (rho red) p (g*h) = actValue (rho red) (actValue (rho red) p g) h := by
  apply unique red
  rw [value_projection,value_projection,value_projection,point_mul]

theorem mul_specialize [IsReduced S] (p : Coord red →ₐ[K] S)
    (g h : G.Point S) (w : S →ₐ[K] R) :
    actValue (rho red) (w.comp p) (Point.extend w g * Point.extend w h) =
      actValue (rho red) (actValue (rho red) (w.comp p) (Point.extend w g)) (Point.extend w h) := by
  have ht := congrArg (AlgHom.comp w) (mul_reduced red p g h)
  rw [act_value_extend,act_value_extend,act_value_extend,map_mul] at ht
  exact ht

theorem mul (p : Coord red →ₐ[K] R) (g h : G.Point R) :
    actValue (rho red) p (g*h) = actValue (rho red) (actValue (rho red) p g) h := by
  let V := Coord red ⊗[K] A
  let W := V ⊗[K] A
  let := red.domain
  let : IsReduced V := reduced_tensor red A
  let : IsReduced W := AffineGroup.Smooth.reduced_tensor (G := G) red.smooth V
  let l : V →ₐ[K] W := includeLeft
  let y : G.Point W := ⟨includeRight⟩
  let u := productMap p g.eval
  let w := productMap u h.eval
  have hl : w.comp l = u := AlgHom.ext (product_left u h.eval)
  have hy : Point.extend w y = h := Point.ext (AlgHom.ext (product_right u h.eval))
  have hp : u.comp (left red) = p := AlgHom.ext (product_left p g.eval)
  have hg : Point.extend u (element red) = g := Point.ext (AlgHom.ext (product_right p g.eval))
  have hev : Point.extend w (Point.extend (R := V) (B := W) l (element red)) = g := by
    change Point.extend (w.comp l) (element red) = g
    rw [hl,hg]
  have ht := mul_specialize red (S := W) (l.comp (left red))
    (Point.extend (R := V) (B := W) l (element red)) y w
  rw [hy,hev,← AlgHom.comp_assoc,hl,hp] at ht
  exact ht

def action : G.AlgebraAction (Coord red) := ⟨rho red,one red,mul red⟩

theorem projection_equivariant :
    (G.coneAction red.smooth).Equivariant (action red) (projection red) :=
  fun p g => value_projection red p g

theorem evaluation_equivariant :
    (G.involutionAction red.smooth).Equivariant (action red) (evaluation red) :=
  fun p g => value_over red (rho_evaluation red) p g

theorem quotient_equivariant : G.extAction.Equivariant (action red) (quotient red) := by
  intro R _ _ p g
  rw [quotient,← AlgHom.comp_assoc,projection_equivariant red,cone_equivariant red,
    AlgHom.comp_assoc]

theorem action_unique {Y : G.AlgebraAction (Coord red)}
    (h : (G.coneAction red.smooth).Equivariant Y (projection red)) : Y = action red := by
  have e : Y.ρ = rho red := (rho_exists red).unique
    (by rw [← Y.point_universal];exact h _ _) (rho_projection red)
  cases Y
  unfold action
  cases e
  rfl

end
end PhaseTwo.IntegrationCover
