import PhaseTwo.IsotypicColumns

/-! # Testing endomorphisms after scalar extension by ground functionals -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {j : J.Isomorphism (H.extendField E)}
open HeightField

/-- The base-change isomorphism on a representation, allowing also an
isomorphism between the extended group and the chosen group model. -/
structure Change (j : J.Isomorphism (H.extendField E)) (V : H.Representation M)
    (W : J.Representation N) where
  e : E ⊗[K] M ≃ₗ[E] N
  lifts : ∀ (u : H.Dual) (x : M),
    W.action (j.inv.dual (upperDual E u)) (e ((1:E) ⊗ₜ[K] x)) =
      e ((1:E) ⊗ₜ[K] V.action u x)

open TensorProduct.AlgebraTensorModule

theorem lifted_slice [Module K N] [IsScalarTower K E N]
    (u : H.Dual) (z : N ⊗[E] (E ⊗[K] A)) :
    Bar.FiniteGroup.slice u.lin (cancelBaseChange K E E N A z) =
      Bar.FiniteGroup.slice (upperDual E u).lin z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
    | tmul c a =>
      rw [cancelBaseChange_tmul,Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple,
        upperDual,Dual.lin_ofLin,LinearMap.liftBaseChange_tmul]
      change u.lin a • (c • x) = (c * algebraMap K E (u.lin a)) • x
      rw [mul_comm,mul_smul,IsScalarTower.algebraMap_smul]

theorem transported_slice (j : J.Isomorphism (H.extendField E)) (u : H.Dual)
    (z : N ⊗[E] B) :
    Bar.FiniteGroup.slice (upperDual E u).lin
      (TensorProduct.congr (LinearEquiv.refl E N) j.coordinates.symm.toLinearEquiv z) =
      Bar.FiniteGroup.slice (j.inv.dual (upperDual E u)).lin z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x b => rw [TensorProduct.congr_tmul,Bar.FiniteGroup.slice_simple,
      Bar.FiniteGroup.slice_simple]; rfl

theorem lifted_separate (j : J.Isomorphism (H.extendField E)) {x y : N ⊗[E] B}
    (h : ∀ u : H.Dual, Bar.FiniteGroup.slice (j.inv.dual (upperDual E u)).lin x =
      Bar.FiniteGroup.slice (j.inv.dual (upperDual E u)).lin y) : x = y := by
  let _ : Module K N := Module.compHom N (algebraMap K E)
  let _ : IsScalarTower K E N := IsScalarTower.of_compHom K E N
  apply (TensorProduct.congr (LinearEquiv.refl E N) j.coordinates.symm.toLinearEquiv).injective
  apply (cancelBaseChange K E E N A).injective
  apply Bar.FiniteGroup.slice_ext_right
  intro f
  change Bar.FiniteGroup.slice (Dual.ofLin H f).lin _ = Bar.FiniteGroup.slice (Dual.ofLin H f).lin _
  rw [lifted_slice,lifted_slice,transported_slice,transported_slice]
  exact h _

theorem rational_iff (j : J.Isomorphism (H.extendField E)) (T : Module.End E N) :
    W.Intertwines W T ↔ ∀ (u : H.Dual) (x : N),
      W.action (j.inv.dual (upperDual E u)) (T x) =
        T (W.action (j.inv.dual (upperDual E u)) x) := by
  constructor
  · exact fun h _ => (Bar.FiniteGroup.intertwines_all _ _ _).mp h _
  intro h x
  apply lifted_separate j
  intro u
  rw [Bar.FiniteGroup.slice_map]
  exact h u x

namespace Change
variable (p : Change j V W)

theorem action (u : H.Dual) (x : E ⊗[K] M) :
    W.action (j.inv.dual (upperDual E u)) (p.e x) = p.e ((V.action u).baseChange E x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [show c ⊗ₜ[K] x = c • ((1:E) ⊗ₜ[K] x) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
      map_smul,map_smul,p.lifts,map_smul,map_smul,LinearMap.baseChange_tmul]

end Change
end
end PhaseTwo.Isotypic
