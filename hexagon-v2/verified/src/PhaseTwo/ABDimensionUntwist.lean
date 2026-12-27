import PhaseTwo.ABDimensionDegree

/-! # Frobenius-semilinear identification on the kernel of a restricted algebra map -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 190000
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (U : Submodule K A) (V : Submodule K B)
    (f : A →ₐ[K] B) (h : ∀ x ∈ U, f x ∈ V)


def component : U →ₗ[K] V :=
  (f.toLinearMap.domRestrict U).codRestrict V (fun x => h x.val x.property)

def twistedComponent : Untwist.sub U →ₗ[K] Untwist.sub V :=
  ((Untwist.extend f).toLinearMap.domRestrict _).codRestrict _
    (fun x => Untwist.mem_sub.mpr (h x.val.val (Untwist.mem_sub.mp x.property)))

def forget : (twistedComponent U V f h).ker ≃+ (component U V f h).ker where
  toFun x := ⟨⟨x.val.val.val,x.val.property⟩,x.property⟩
  invFun y := ⟨⟨Untwist.of K _ y.val.val,y.val.property⟩,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem forget_smul (c : K) (x : (twistedComponent U V f h).ker) :
    forget U V f h (c • x) = c^2 • forget U V f h x :=
  Subtype.ext (Subtype.ext (Untwist.val_smul c x.val.val))

theorem forget_finrank [IsAlgClosed K] :
    Module.finrank K (component U V f h).ker = Module.finrank K (twistedComponent U V f h).ker := by
  let b := Module.Basis.ofVectorSpace K (twistedComponent U V f h).ker
  let b' : Module.Basis (Module.Basis.ofVectorSpaceIndex K (twistedComponent U V f h).ker)
      K (component U V f h).ker :=
    @Module.Basis.mapCoeffs _ K (twistedComponent U V f h).ker _ _ _ b K _
    (component U V f h).ker.module (frobeniusEquiv K 2)
    (fun c x => Subtype.ext (Subtype.ext (Untwist.val_smul c x.val.val).symm))
  exact (Module.finrank_eq_nat_card_basis b').trans (Module.finrank_eq_nat_card_basis b).symm

end
end PhaseTwo.ABDimension
