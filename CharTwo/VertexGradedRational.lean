import CharTwo.VertexGradedAction
import CharTwo.VertexCupGrading
import CharTwo.VertexCupFinite

/-!
# Rationality of the graded dual from a fixed generator

A fixed generator identifies every component with a stable subspace
of the original algebra. Transport the coaction through that inclusion
and verify the coaction laws by slicing. No rationality is imposed on
the infinite coinduced terms of the resolution.
-/

noncomputable section
namespace CharTwo
open scoped TensorProduct
set_option autoImplicit false

variable {K C R M N : Type} [Field K] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K C}

namespace AffineGroup.Representation

open Bar.FiniteGroup

/-- A subrepresentation in arbitrary coordinates, without finiteness assumptions. -/
theorem induce (V : G.Representation M) (f : N →ₗ[K] M) (hf : Function.Injective f)
    (stable : ∀ u : G.Dual, ∀ x, V.action u (f x) ∈ f.range) :
    ∃ Y : G.Representation N, Y.Intertwines V f := by
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let ρ := (TensorProduct.map r LinearMap.id).comp (V.coact.comp f)
  let op (u : G.Dual) := (Bar.FiniteGroup.slice u.lin).comp ρ
  have prop (u : G.Dual) (x : N) : V.action u (f x) = f (op u x) := by
    change _ = f (Bar.FiniteGroup.slice u.lin (TensorProduct.map r LinearMap.id (V.coact (f x))))
    rw [Bar.FiniteGroup.slice_map]
    change _ = f (r (V.action u (f x)))
    obtain ⟨y,hy⟩ := stable u x
    rw [←hy]
    exact congrArg f (LinearMap.congr_fun hr y).symm
  have h₁ (x : N) : op 1 x = x := by
    apply hf
    rw [←prop,map_one,one_apply_eq_self]
  have hm (u v : G.Dual) (x : N) : op (u*v) x = op u (op v x) := by
    apply hf
    rw [←prop,←prop,←prop,map_mul,mul_apply_eq_comp]
  refine ⟨⟨ρ,h₁,?_⟩, (intertwines_all _ _ _).mpr prop⟩
  intro x
  apply slice_ext_right
  intro v
  apply slice_ext_right
  intro u
  rw [Bar.FiniteGroup.slice_map]
  exact (hm (Dual.ofLin G u) (Dual.ofLin G v) x).symm.trans
    (slice_coproduct G (Dual.ofLin G u) (Dual.ofLin G v) _).symm

theorem equals_on_points (hd : G.separating) {Y Z : G.Representation N}
    (h : ∀ (g : G.Point K) x, onPoints Y g x = onPoints Z g x) : Y = Z :=
  Comodule.ext fun x => hd.tensor fun g => h g x

end AffineGroup.Representation

namespace Canonical.Graded

open AffineGroup
variable {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R} (h : Graded U X)
    {i j p : ℤ} {n : ℕ}

theorem localAction_scale (g : G.Point K) (a : U.space i) (e : i+j = p)
    (x : LocalCohomology U n j) :
    h.localAction g n p (localMul n a e x) =
      localMul n (h.scalar g i a) e (h.localAction g n j x) := by
  obtain ⟨z,rfl⟩ := cls_surjective U n j x
  rw [localMul_cls,h.localAction_cls,h.localAction_cls,localMul_cls]
  exact congrArg (cls U n p) (Subtype.ext (action_smul X g (n+1) a.val z.val))

theorem omegaAction_scale (g : G.Point K) (a : U.space i) (w : Omega U n p) :
    h.omegaAction n (i+p) g (omegaMul a w) = omegaMul (h.scalar g i a) (h.omegaAction n p g w) := by
  apply LinearMap.ext
  intro x
  have e : i + -(i+p) = -p := by omega
  change w (localMul n a e (h.localAction g⁻¹ n _ x)) =
    w (h.localAction g⁻¹ n _ (localMul n (h.scalar g i a) e x))
  have he : h.scalar g⁻¹ i (h.scalar g i a) = a := by
    simpa only [inv_inv] using h.scalar_inverse g⁻¹ i a
  rw [h.localAction_scale,he]

theorem realize (π : G.Point K →* Module.End K N) (f : U.space i ≃ₗ[K] N)
    (hf : ∀ g a, π g (f a) = f (h.scalar g i a))
    (stable : ∀ (u : G.Dual) (a : U.space i), X.rep.action u a.val ∈ U.space i) :
    ∃ Y : G.Representation N, (∀ g x, Representation.onPoints Y g x = π g x) ∧
      Y.Intertwines X.rep ((U.space i).subtype.comp f.symm.toLinearMap) := by
  let r := (U.space i).subtype.comp f.symm.toLinearMap
  have hr : Function.Injective r := Subtype.val_injective.comp f.symm.injective
  obtain ⟨Y,hY⟩ := Representation.induce X.rep r hr (fun u x =>
    ⟨f ⟨_,stable u (f.symm x)⟩,congrArg Subtype.val (f.symm_apply_apply _)⟩)
  refine ⟨Y,fun g x => hr ?_,hY⟩
  obtain ⟨a,rfl⟩ := f.surjective x
  have he := (Bar.FiniteGroup.intertwines_all _ _ _).mp hY (G.pointDual g) (f a)
  change r (Y.action (G.pointDual g) _) = _
  rw [←he,hf]
  change Representation.onPoints X.rep g (f.symm (f a)).val =
    (f.symm (f (h.scalar g i a))).val
  rw [X.act_rep,f.symm_apply_apply,f.symm_apply_apply]
  rfl

end Canonical.Graded
end CharTwo
