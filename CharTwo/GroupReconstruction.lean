import CharTwo.GroupFunctor

/-!
# Uniqueness of the reconstructed group scheme

Multiplicativity of the representing bijections, for all algebras,
determines all three Hopf operations. In particular applying the
construction to an affine group recovers that group literally.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

namespace AffineGroup

variable (G : AffineGroup K A)

def asFunctor : GroupFunctor K where
  obj R _ _ := G.Point R
  group _ _ _ := inferInstance
  map := Point.extend
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

def asCoordinates : G.asFunctor.Coordinates A where
  chart _ _ _ := ⟨fun p => ⟨p⟩,fun p => p.eval,fun _ => rfl,fun _ => rfl⟩
  natural _ _ := rfl

theorem universal_product :
    ((⟨includeLeft⟩ : G.Point (A ⊗[K] A)) * ⟨includeRight⟩).eval = G.Δ := by
  apply AlgHom.ext
  intro a
  rw [Point.mul_eval]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,hs,ht]
  | tmul b c =>
    rw [productMap_apply_tmul]
    change (b ⊗ₜ[K] (1:A)) * ((1:A) ⊗ₜ[K] c) = _
    rw [tmul_mul_tmul,mul_one,one_mul]

theorem hopf_ext {H : AffineGroup K A} (h : G.Δ = H.Δ) (e : G.ε = H.ε) (s : G.σ = H.σ) :
    G = H := by
  cases G
  cases H
  cases h
  cases e
  cases s
  rfl

end AffineGroup

namespace GroupFunctor.Coordinates
open AffineGroup
variable {F : GroupFunctor K} (P : F.Coordinates A) {G : AffineGroup K A}

def Realizes (G : AffineGroup K A) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (x y : G.Point S),
    P.chart S (x*y).eval = P.chart S x.eval * P.chart S y.eval

theorem realizes : P.Realizes P.groupScheme :=
  fun _ _ _ _ _ => map_mul (P.points _) _ _

variable {P}

def Realizes.equiv (h : P.Realizes G) (R : Type) [CommRing R] [Algebra K R] :
    G.Point R ≃* F.obj R where
  toFun x := P.chart R x.eval
  invFun x := ⟨(P.chart R).symm x⟩
  left_inv p := Point.ext ((P.chart R).symm_apply_apply p.eval)
  right_inv x := (P.chart R).apply_symm_apply x
  map_mul' := h R

theorem Realizes.unique (h : P.Realizes G) : G = P.groupScheme := by
  apply G.hopf_ext
  · rw [← G.universal_product]
    exact (P.chart _).injective ((h _ _ _).trans ((P.chart _).apply_symm_apply _).symm)
  · exact (P.chart K).injective ((map_one (h.equiv K)).trans ((P.chart K).apply_symm_apply _).symm)
  · exact (P.chart A).injective
      ((map_inv (h.equiv A) G.generic).trans ((P.chart A).apply_symm_apply _).symm)

theorem unique (P : F.Coordinates A) : ∃! G : AffineGroup K A, P.Realizes G :=
  ⟨_,P.realizes,fun _ h => h.unique⟩

end GroupFunctor.Coordinates

theorem AffineGroup.recovered (G : AffineGroup K A) : G.asCoordinates.groupScheme = G :=
  (GroupFunctor.Coordinates.Realizes.unique (P := G.asCoordinates) (G := G)
    (fun _ _ _ _ _ => rfl)).symm

end
end CharTwo

