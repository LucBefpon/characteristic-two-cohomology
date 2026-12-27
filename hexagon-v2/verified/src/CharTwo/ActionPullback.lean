import CharTwo.ActionSubquotient

/-! # Equivariance along a homomorphism on arbitrary test algebras -/
namespace CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : H.AlgebraAction D} {f : G.Hom H} {p : D →ₐ[K] C}

theorem over_tensor : X.Over Y f p ↔ ∀ d,
    X.ρ (p d) = Algebra.TensorProduct.map p f.pull (Y.ρ d) := by
  constructor
  · intro h d
    rw [← X.point_universal,← AlgHom.comp_apply,h,point_def]
    generalize Y.ρ d = t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add,hs,ht,map_add]
    | tmul y b =>
      rw [productMap_apply_tmul,Algebra.TensorProduct.map_tmul]
      change (p y ⊗ₜ[K] (1:A)) * ((1:C) ⊗ₜ[K] f.pull b) = _
      rw [tmul_mul_tmul,mul_one,one_mul]
  intro h R _ _ q g
  apply AlgHom.ext
  intro d
  rw [AlgHom.comp_apply,point_def,h,point_def]
  generalize Y.ρ d = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,map_add,hs,ht,map_add]
  | tmul y b =>
    rw [Algebra.TensorProduct.map_tmul,productMap_apply_tmul,productMap_apply_tmul]
    rfl

theorem slice_pull (f : G.Hom H) (p : D →ₐ[K] C) (u : G.Dual) (t : D ⊗[K] B) :
    Bar.FiniteGroup.slice u.lin (Algebra.TensorProduct.map p f.pull t) =
    p (Bar.FiniteGroup.slice (f.dual u).lin t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add,hs,ht]
  | tmul y b =>
    rw [Algebra.TensorProduct.map_tmul,Bar.FiniteGroup.slice_simple,
      Bar.FiniteGroup.slice_simple,map_smul,f.dual_lin]

theorem over_action : X.Over Y f p ↔
    ∀ u : G.Dual, ∀ d, X.rep.action u (p d) = p (Y.rep.action (f.dual u) d) := by
  rw [over_tensor]
  constructor
  · intro h u d
    change Bar.FiniteGroup.slice u.lin (X.ρ (p d)) = _
    rw [h,slice_pull]
    rfl
  intro h d
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  exact (h (Dual.ofLin G u) d).trans (slice_pull f p (Dual.ofLin G u) _).symm

end
end CharTwo.AffineGroup.AlgebraAction

