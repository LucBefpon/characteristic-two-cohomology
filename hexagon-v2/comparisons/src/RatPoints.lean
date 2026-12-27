import RatFixed
import CharTwo.VertexRationalExact
import CharTwo.GroupReconstruction

/-!
# Rational modules defined by natural actions on scalar extensions

A natural family of R-linear actions of G(R) on R ⊗ M determines an
actual coaction, by evaluating at the universal A-valued point. We use
the two points over A ⊗ A to prove coassociativity. No assumptions of
smoothness, reducedness or finite dimension occur in reconstruction.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup
open AffineGroup.Representation
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
open scoped TensorProduct
set_option autoImplicit false

variable {K A M N R S : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}

structure PointRep (G : AffineGroup K A) (M : Type) [AddCommGroup M] [Module K M] where
  act : ∀ (R : Type) [CommRing R] [Algebra K R], G.Point R →* Module.End R (R ⊗[K] M)
  natural : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (f : R →ₐ[K] S) (g : G.Point R) (x : R ⊗[K] M),
    TensorProduct.map f.toLinearMap LinearMap.id (act R g x) =
      act S (Point.extend f g) (TensorProduct.map f.toLinearMap LinearMap.id x)

namespace PointRep
variable (X : PointRep G M)

def ofComodule (V : Comodule G M) : PointRep G M where
  act := onTest V
  natural f g x := onTest_natural V f g x

def coaction : M →ₗ[K] M ⊗[K] A :=
  (TensorProduct.comm K A M).toLinearMap.comp
    (((X.act A G.generic).restrictScalars K).comp (TensorProduct.mk K A M 1))

theorem recover (g : G.Point R) (m : M) :
    specialize g.eval.toLinearMap (X.coaction m) = X.act R g (1 ⊗ₜ[K] m) := by
  have h (z : A ⊗[K] M) :
      specialize g.eval.toLinearMap (TensorProduct.comm K A M z) =
        TensorProduct.map g.eval.toLinearMap LinearMap.id z := by
    induction z using TensorProduct.inductionOn with
    | tmul a m => rfl
    | add z t hz ht => rw [map_add, map_add, map_add, hz, ht]
  have e := X.natural g.eval G.generic (1 ⊗ₜ[K] m)
  rw [extend_generic, TensorProduct.map_tmul, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, map_one] at e
  exact (h _).trans e

theorem recover_tmul (g : G.Point R) (r : R) (m : M) :
    X.act R g (r ⊗ₜ[K] m) = r • specialize g.eval.toLinearMap (X.coaction m) := by
  rw [recover, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem counit (m : M) : Bar.FiniteGroup.slice G.ε.toLinearMap (X.coaction m) = m := by
  have e (t : M ⊗[K] A) :
      Bar.FiniteGroup.slice G.ε.toLinearMap t =
        TensorProduct.lid K M (specialize (1 : G.Point K).eval.toLinearMap t) := by
    induction t using TensorProduct.inductionOn with
    | add r s hr hs => rw [map_add, map_add, map_add, hr, hs]
    | tmul m a => rw [Bar.FiniteGroup.slice_simple, specialize_tmul, TensorProduct.lid_tmul]; rfl
  rw [e, recover, map_one]
  change TensorProduct.lid K M ((1 : K) ⊗ₜ[K] m) = m
  rw [TensorProduct.lid_tmul, one_smul]

private theorem assoc_tensor (a : A) (t : M ⊗[K] A) :
    (includeRight : A →ₐ[K] A ⊗[K] A) a •
        specialize (includeLeft : A →ₐ[K] A ⊗[K] A).toLinearMap t =
      TensorProduct.comm K M (A ⊗[K] A)
        (TensorProduct.assoc K M A A (t ⊗ₜ[K] a)) := by
  induction t using TensorProduct.inductionOn with
  | add r s hr hs => rw [map_add, smul_add, TensorProduct.add_tmul, map_add, map_add, hr, hs]
  | tmul m b =>
    rw [specialize_tmul, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.assoc_tmul,
      TensorProduct.comm_tmul]
    change (((1 : A) ⊗ₜ[K] a) * (b ⊗ₜ[K] (1 : A))) ⊗ₜ[K] m = _
    rw [tmul_mul_tmul, one_mul, mul_one]

theorem assoc_left (t : M ⊗[K] A) :
    X.act (A ⊗[K] A) ⟨includeLeft⟩
      (specialize (includeRight : A →ₐ[K] A ⊗[K] A).toLinearMap t) =
        TensorProduct.comm K M (A ⊗[K] A) (TensorProduct.assoc K M A A
          (TensorProduct.map X.coaction LinearMap.id t)) := by
  induction t using TensorProduct.inductionOn with
  | add r s hr hs => simp only [map_add, hr, hs]
  | tmul m a =>
    rw [specialize_tmul, X.recover_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    exact assoc_tensor a _

theorem coassoc (m : M) :
    TensorProduct.map X.coaction LinearMap.id (X.coaction m) =
      (TensorProduct.assoc K M A A).symm
        (TensorProduct.map LinearMap.id G.Δ.toLinearMap (X.coaction m)) := by
  apply (TensorProduct.assoc K M A A).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (TensorProduct.comm K M (A ⊗[K] A)).injective
  rw [← X.assoc_left]
  let g : G.Point (A ⊗[K] A) := ⟨includeLeft⟩
  let h : G.Point (A ⊗[K] A) := ⟨includeRight⟩
  change X.act _ g (specialize h.eval.toLinearMap (X.coaction m)) =
    specialize G.Δ.toLinearMap (X.coaction m)
  rw [X.recover h, ← mul_apply_eq_comp, ← map_mul, ← X.recover (g*h)]
  exact congrArg (fun f : A →ₐ[K] A ⊗[K] A => specialize f.toLinearMap (X.coaction m))
    G.universal_product

def comodule : Comodule G M := ⟨X.coaction, X.counit, X.coassoc⟩

theorem coaction_ofComodule (V : Comodule G M) : (ofComodule V).comodule = V := by
  apply Comodule.ext
  intro m
  change TensorProduct.comm K A M (onTest V A G.generic (1 ⊗ₜ[K] m)) = V.coact m
  rw [onTest_tmul, one_smul]
  generalize V.coact m = t
  induction t using TensorProduct.inductionOn with
  | tmul m a => rfl
  | add t r ht hr => rw [map_add, map_add, ht, hr]

theorem ofComodule_comodule : ofComodule X.comodule = X := by
  have h : (ofComodule X.comodule).act = X.act := by
    funext R _ _
    apply MonoidHom.ext
    intro g
    apply TensorProduct.AlgebraTensorModule.ext
    intro r m
    exact (onTest_tmul X.comodule g r m).trans (X.recover_tmul g r m).symm
  generalize ofComodule X.comodule = Y at *
  cases X
  cases Y
  congr

def equiv (G : AffineGroup K A) (M : Type) [AddCommGroup M] [Module K M] :
    PointRep G M ≃ Comodule G M :=
  ⟨comodule, ofComodule, ofComodule_comodule, coaction_ofComodule⟩

end PointRep
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.PointRep.equiv
