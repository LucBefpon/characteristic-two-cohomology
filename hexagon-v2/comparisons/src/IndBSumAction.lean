import IndBSum
import CharTwo.BarGradedHeightAction

/-!
On the direct sum, act by transport of each section on the associated
line. This makes the comparison of R-algebras equivariant for every
R-point. The action is defined without choosing a release presentation.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup
open scoped DirectSum TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A S : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)
  (R : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def translateSum (u : G.Point R) : Module.End R (SectionAlgebra d red R) :=
  DirectSum.lmap (M := Piece d red R) (N := Piece d red R) (fun i => act d red i.val R u)

theorem translateSum_apply (u : G.Point R) (x : SectionAlgebra d red R) (i : d.Λ) :
    translateSum d red R u x i = act d red i.val R u (x i) := rfl

theorem translateSum_entry (u : G.Point R) (i : d.Λ) (x : Piece d red R i) :
    translateSum d red R u (entry d red R i x) = entry d red R i (act d red i.val R u x) :=
  DirectSum.lmap_lof (M := Piece d red R) (N := Piece d red R)
    (fun j => act d red j.val R u) i x

theorem translateSum_one (u : G.Point R) : translateSum d red R u 1 = 1 := by
  rw [←entry_one,translateSum_entry]
  apply congrArg (entry d red R 0)
  apply H0.ext
  intro S _ _ f g
  change (H0.translate u (unit d red R)).value f g = _
  rw [H0.translate_value,unit_value,unit_value]

theorem translateSum_mul (u : G.Point R) (x y : SectionAlgebra d red R) :
    translateSum d red R u (x*y) = translateSum d red R u x * translateSum d red R u y := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul,map_zero,zero_mul]
  | add x y hx hy => rw [add_mul,map_add,map_add,add_mul,hx,hy]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero,map_zero,mul_zero]
    | add y z hy hz => rw [mul_add,map_add,map_add,mul_add,hy,hz]
    | of j y =>
      change translateSum d red R u (entry d red R i x * entry d red R j y) =
        translateSum d red R u (entry d red R i x) * translateSum d red R u (entry d red R j y)
      rw [entry_mul,translateSum_entry,translateSum_entry,translateSum_entry,entry_mul]
      exact congrArg (entry d red R (i+j)) (product_action d red i.val j.val u x y)

def sumAction : G.Point R →* (SectionAlgebra d red R →ₐ[R] SectionAlgebra d red R) where
  toFun u := AlgHom.ofLinearMap (translateSum d red R u)
    (translateSum_one d red R u) (translateSum_mul d red R u)
  map_one' := by
    apply AlgHom.ext
    intro x
    apply DirectSum.ext
    intro i
    exact H0.translate_one (x i)
  map_mul' u v := by
    apply AlgHom.ext
    intro x
    apply DirectSum.ext
    intro i
    exact H0.translate_mul u v (x i)

theorem sumAction_apply (u : G.Point R) (x : SectionAlgebra d red R) (i : d.Λ) :
    sumAction d red R u x i = H0.translate u (x i) := rfl

theorem sumAction_natural (u : G.Point R) (x : SectionAlgebra d red R)
    (f : R →ₐ[K] S) (i : d.Λ) :
    (sumAction d red R u x i).restrict f = H0.translate (Point.extend f u) ((x i).restrict f) :=
  H0.action_natural u (x i) f

local notation "sep" => G.separating_of_smooth red.smooth

theorem overSum_equivariant {Z : G.AlgebraAction d.SectionSum}
    (hZ : Flag.Data.SectionAction (d := d) sep Z) (u : G.Point R) (x : R ⊗[K] d.SectionSum) :
    overSum d red R (Z.rep.onTest R u x) = sumAction d red R u (overSum d red R x) := by
  apply DirectSum.ext
  intro i
  rw [overSum_apply,sumAction_apply,overSum_apply]
  erw [←Representation.DirectAction.project hZ i R u x]
  exact equivariant d red i.val u _

#print axioms sumAction
#print axioms overSum_equivariant
end IndB.Borel
