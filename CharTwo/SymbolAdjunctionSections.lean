import CharTwo.SymbolAdjunctionRegular

/-!
# Frobenius reciprocity for rational sections of a character

The regularity and right transformation law identify the section
space with an explicit subspace of the left regular representation.
The adjunction works for arbitrary group schemes and characters in
any such realization. It will be applied to the actual costandard
sections and each presentation of the opposite Borel.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Representation
noncomputable section
set_option autoImplicit false
variable {K A B M N P S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {D : AffineGroup K B}

structure SectionModel (j : D.Hom G) (χ : D.NaturalCharacter) (W : G.Representation N) where
  coordinate : W.homSpace G.leftRegular.rep
  injective : Function.Injective coordinate.val
  sections : ∀ a : A, a ∈ coordinate.val.range ↔
    ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (b : D.Point S),
      (g * (j.point b)⁻¹).eval a = (χ.hom S b : S) * g.eval a

namespace SectionModel
variable {j : D.Hom G} {χ : D.NaturalCharacter} {W : G.Representation N}
    (X : SectionModel j χ W) (V : G.Representation M)

/-- Evaluation at the identity element is equivariant for the subgroup. -/
def atOne : (W.pullAlong j).homSpace χ.line := by
  refine ⟨G.ε.toLinearMap.comp X.coordinate.val,(W.line_iff j χ _).mpr ?_⟩
  intro S _ _ b x
  rw [W.regular_test X.coordinate,eval_one_test]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,mul_add]
  | tmul s x =>
    rw [LinearMap.baseChange_tmul,LinearMap.liftBaseChange_tmul,LinearMap.liftBaseChange_tmul,
      AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,smul_eq_mul,smul_eq_mul]
    have h := (X.sections _).mp (LinearMap.mem_range_self X.coordinate.val x) S 1 b
    rw [one_mul] at h
    rw [h,mul_left_comm]

def evaluation : V.homSpace W →ₗ[K] (V.pullAlong j).homSpace χ.line where
  toFun p := HomSpace.comp X.atOne (HomSpace.restrict j p)
  map_add' p q := Subtype.ext (LinearMap.ext fun m => map_add X.atOne.val (p.val m) (q.val m))
  map_smul' c p := Subtype.ext (LinearMap.ext fun m => map_smul X.atOne.val c (p.val m))

theorem evaluation_apply (p : V.homSpace W) (x : M) :
    (X.evaluation V p).val x = G.ε (X.coordinate.val (p.val x)) := rfl

theorem evaluation_injective : Function.Injective (X.evaluation V) := by
  intro p q h
  have he : HomSpace.comp X.coordinate p = HomSpace.comp X.coordinate q :=
    (V.regularEquiv).injective (congrArg Subtype.val h)
  exact Subtype.ext (LinearMap.ext fun m => X.injective
    (LinearMap.congr_fun (congrArg Subtype.val he) m))

def lift (l : (V.pullAlong j).homSpace χ.line) : M →ₗ[K] N :=
  (LinearEquiv.ofInjective X.coordinate.val X.injective).symm.toLinearMap.comp
    ((V.inverseCoeff l.val).codRestrict _ (fun m =>
      (X.sections _).mpr fun _ _ _ => V.inverseCoeff_right j χ l m))

theorem coordinate_lift (l : (V.pullAlong j).homSpace χ.line) (x : M) :
    X.coordinate.val (X.lift V l x) = V.inverseCoeff l.val x := by
  let e := LinearEquiv.ofInjective X.coordinate.val X.injective
  exact congrArg Subtype.val (e.apply_symm_apply ⟨V.inverseCoeff l.val x,
    (X.sections _).mpr fun _ _ _ => V.inverseCoeff_right j χ l x⟩)

def induce (l : (V.pullAlong j).homSpace χ.line) : V.homSpace W := by
  refine ⟨X.lift V l,(Bar.FiniteGroup.intertwines_all _ _ _).mpr ?_⟩
  intro u m
  apply X.injective
  rw [←(Bar.FiniteGroup.intertwines_all _ _ _).mp X.coordinate.property,
    X.coordinate_lift,X.coordinate_lift]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp (V.inverseCoeff_left l.val) u m

theorem evaluation_induce (l : (V.pullAlong j).homSpace χ.line) :
    X.evaluation V (X.induce V l) = l := by
  apply Subtype.ext
  apply LinearMap.ext
  intro m
  change G.ε (X.coordinate.val (X.lift V l m)) = l.val m
  rw [X.coordinate_lift,V.eval_inverseCoeff]

def reciprocity : V.homSpace W ≃ₗ[K] (V.pullAlong j).homSpace χ.line :=
  LinearEquiv.ofLinearMap (X.evaluation V)
    { toFun := X.induce V
      map_add' := fun l k => X.evaluation_injective V (by
        rw [X.evaluation_induce,map_add,X.evaluation_induce,X.evaluation_induce])
      map_smul' := fun c l => X.evaluation_injective V (by
        rw [X.evaluation_induce,map_smul,X.evaluation_induce]; rfl) }
    (LinearMap.ext (X.evaluation_induce V))
    (LinearMap.ext fun p => X.evaluation_injective V (X.evaluation_induce V _))

theorem reciprocity_apply (p : V.homSpace W) (x : M) :
    (X.reciprocity V p).val x = G.ε (X.coordinate.val (p.val x)) := rfl

theorem reciprocity_symm (l : (V.pullAlong j).homSpace χ.line) (x : M) :
    X.coordinate.val (((X.reciprocity V).symm l).val x) = G.σ (V.coeff l.val x) :=
  X.coordinate_lift V l x

theorem reciprocity_symm_test (l : (V.pullAlong j).homSpace χ.line)
    (x : M) (g : G.Point S) :
    g.eval (X.coordinate.val (((X.reciprocity V).symm l).val x)) =
      Representation.scalar S l.val (V.onTest S g⁻¹ (1 ⊗ₜ[K] x)) := by
  rw [X.reciprocity_symm,←Point.inv_eval,V.coeff_test]

theorem natural {U : G.Representation P} (u : U.homSpace V) (p : V.homSpace W) :
    X.reciprocity U (HomSpace.comp p u) =
      HomSpace.comp (X.reciprocity V p) (HomSpace.restrict j u) := rfl

theorem natural_symm {U : G.Representation P} (u : U.homSpace V)
    (l : (V.pullAlong j).homSpace χ.line) :
    (X.reciprocity U).symm (HomSpace.comp l (HomSpace.restrict j u)) =
      HomSpace.comp ((X.reciprocity V).symm l) u := by
  apply (X.reciprocity U).injective
  rw [LinearEquiv.apply_symm_apply,X.natural,LinearEquiv.apply_symm_apply]

end SectionModel
end
end CharTwo.AffineGroup
