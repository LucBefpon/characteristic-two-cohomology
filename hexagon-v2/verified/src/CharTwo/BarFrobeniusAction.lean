import CharTwo.ActionSubquotient

/-!
# Factoring rational algebra actions through dominant homomorphisms

For injective comorphisms the matrix coefficient test suffices for an
actual action of the target group, with equivariance on all test algebras.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {H : AffineGroup K C}

theorem Hom.dual_surjective (f : G.Hom H) (hi : Function.Injective f.pull) :
    Function.Surjective f.dual := by
  obtain ⟨r,hr⟩ := f.pull.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  intro v
  exact ⟨Dual.ofLin G (v.lin.comp r), Dual.ext fun c => congrArg v.lin (LinearMap.congr_fun hr c)⟩

namespace AlgebraAction

def liftRight (B : Type) [CommRing B] [Algebra K B] (j : C →ₐ[K] A) :
    B ⊗[K] C →ₐ[K] B ⊗[K] A := Algebra.TensorProduct.map (AlgHom.id K B) j

theorem slice_right (j : C →ₐ[K] A) (u : B →ₗ[K] K) (x : B ⊗[K] C) :
    slice u (liftRight B j x) = j (slice u x) := by
  induction x using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add,hs,ht]
  | tmul b c =>
    rw [liftRight,Algebra.TensorProduct.map_tmul,slice_tmul,slice_tmul,map_smul]
    rfl

theorem liftRight_inj (B : Type) [CommRing B] [Algebra K B]
    (j : C →ₐ[K] A) (hi : Function.Injective j) : Function.Injective (liftRight B j) := by
  intro x y h
  apply slice_ext
  intro u
  apply hi
  rw [← slice_right,← slice_right,h]

theorem liftRight_mem (j : C →ₐ[K] A) (hi : Function.Injective j) (x : B ⊗[K] A)
    (h : ∀ u : B →ₗ[K] K, slice u x ∈ j.range) : x ∈ (liftRight B j).range := by
  obtain ⟨r,hr⟩ := j.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  rw [AlgHom.mem_range]
  refine ⟨r.lTensor B x,?_⟩
  apply slice_ext
  intro u
  rw [slice_right,← slice_natural]
  obtain ⟨c,hc⟩ := (AlgHom.mem_range j).mp (h u)
  rw [← hc]
  exact congrArg j (LinearMap.congr_fun hr c)

theorem operator_right (f : G.Hom H) (x : B ⊗[K] C) (u : G.Dual) :
    Bar.FiniteGroup.slice (f.dual u).lin x = Bar.FiniteGroup.slice u.lin (liftRight B f.pull x) := by
  induction x using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add,hs,ht]
  | tmul b c =>
    rw [liftRight,Algebra.TensorProduct.map_tmul,Bar.FiniteGroup.slice_simple,
      Bar.FiniteGroup.slice_simple]
    rfl

theorem over_id_iff {X : G.AlgebraAction B} {Y : H.AlgebraAction B} {f : G.Hom H} :
    X.Over Y f (AlgHom.id K B) ↔ ∀ b, liftRight B f.pull (Y.ρ b) = X.ρ b := by
  constructor
  · intro h b
    let q : B →ₐ[K] B ⊗[K] A := includeLeft
    let g : G.Point (B ⊗[K] A) := ⟨includeRight⟩
    have he : X.ρ b = Y.point q (f.point g) b := by
      rw [← X.point_universal]
      exact DFunLike.congr_fun (h q g) b
    rw [he,point_def]
    generalize Y.ρ b = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul b c =>
      rw [liftRight,Algebra.TensorProduct.map_tmul,productMap_apply_tmul]
      change b ⊗ₜ[K] f.pull c = (b ⊗ₜ[K] (1 : A)) * ((1 : B) ⊗ₜ[K] f.pull c)
      rw [tmul_mul_tmul,one_mul,mul_one]
  · intro h R _ _ q g
    apply AlgHom.ext
    intro b
    rw [AlgHom.comp_apply,AlgHom.id_apply,point_def,← h,point_def]
    generalize Y.ρ b = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b c =>
      rw [liftRight,Algebra.TensorProduct.map_tmul,productMap_apply_tmul,productMap_apply_tmul]
      rfl

theorem factors_iff (X : G.AlgebraAction B) (f : G.Hom H) (hi : Function.Injective f.pull) :
    (∀ b u, Representation.coeff X.rep u b ∈ f.pull.range) ↔
      ∃ Y : H.AlgebraAction B, X.Over Y f (AlgHom.id K B) := by
  constructor
  · intro h
    let i := liftRight B f.pull
    let e := AlgEquiv.ofInjective i (liftRight_inj B f.pull hi)
    have hm (b : B) : X.ρ b ∈ i.range := liftRight_mem _ hi _ (h b)
    let ρ := e.symm.toAlgHom.comp (X.ρ.codRestrict _ hm)
    have he (b : B) : i (ρ b) = X.ρ b :=
      congrArg Subtype.val (e.apply_symm_apply ((X.ρ.codRestrict _ hm) b))
    have ho (u : G.Dual) (b : B) : operator H ρ (f.dual u) b = X.rep.action u b := by
      change Bar.FiniteGroup.slice _ (ρ b) = Bar.FiniteGroup.slice _ (X.ρ b)
      rw [operator_right,← he]
    have h₁ (b : B) : operator H ρ 1 b = b := by
      rw [← map_one f.dual,ho,map_one,one_apply_eq_self]
    have h₂ (u v : H.Dual) (b : B) : operator H ρ (u*v) b = operator H ρ u (operator H ρ v b) := by
      obtain ⟨u,rfl⟩ := f.dual_surjective hi u
      obtain ⟨v,rfl⟩ := f.dual_surjective hi v
      rw [← map_mul,ho,ho,ho,map_mul,mul_apply_eq_comp]
    exact ⟨ofOperator H ρ h₁ h₂,over_id_iff.mpr he⟩
  · rintro ⟨Y,h⟩ b u
    refine ⟨Representation.coeff Y.rep u b,?_⟩
    change f.pull (slice u (Y.ρ b)) = slice u (X.ρ b)
    rw [← slice_right,over_id_iff.mp h]

end AlgebraAction
end
end CharTwo.AffineGroup
