import PhaseTwo.ManuscriptPicardGeneric
import PhaseTwo.GaloisProjectionFixed

/-!
# Descent of the normalized trivialization from a splitting field

A rational origin fixes the scale of one generator. Since every unit
upstairs is constant, the transition to any Galois conjugate is the
identity. This argument uses no perfection assumption on the ground field.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open Algebra.TensorProduct GaloisProjection GaloisAction

variable {K L A R E : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    [CommRing R] [Field E] [Algebra R E] [IsFractionRing R E] {I J : Submodule R E}

def ScalarUnits (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ a : A, IsUnit a → ∃ c : K, a = algebraMap K A c

def up (L : Type) [Field L] [Algebra K L] : A →ₐ[K] L ⊗[K] A := includeRight

theorem up_injective (L : Type) [Field L] [Algebra K L] :
    Function.Injective (up (K := K) (A := A) L) := one_injective L

def origin (L : Type) [Field L] [Algebra K L] (e : A →ₐ[K] K) : L ⊗[K] A →ₐ[L] L :=
  Algebra.TensorProduct.lift (AlgHom.id L L) ((Algebra.ofId K L).comp e)
    (fun _ _ => Commute.all _ _)

theorem origin_tmul (e : A →ₐ[K] K) (c : L) (a : A) :
    origin L e (c ⊗ₜ[K] a) = c * algebraMap K L (e a) := by
  rw [origin,lift_tmul]
  rfl

theorem origin_permute (e : A →ₐ[K] K) (σ : L ≃ₐ[K] L) (z : L ⊗[K] A) :
    origin L e (permute σ z) = σ (origin L e z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c a => rw [permute_tmul,origin_tmul,origin_tmul,map_mul,σ.commutes]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]

theorem ScalarUnits.descend (e : A →ₐ[K] K) (hs : ScalarUnits L (L ⊗[K] A)) :
    ScalarUnits K A := by
  intro a ha
  obtain ⟨c,hc⟩ := hs _ (ha.map (up (K := K) L))
  have h : algebraMap K L (e a) = c := by
    have he := congrArg (origin L e) hc
    change origin L e ((1:L) ⊗ₜ[K] a) = _ at he
    rw [origin_tmul,one_mul,(origin L e).commutes] at he
    exact he
  refine ⟨e a,up_injective (K := K) (A := A) L ?_⟩
  rw [hc,AlgHom.commutes,← h]
  exact (IsScalarTower.algebraMap_apply K L (L ⊗[K] A) _).symm

theorem fixed_factors (e : A →ₐ[K] K) (hs : ScalarUnits L (L ⊗[K] A))
    (h : I * J = 1) (f : R →+* A) {u : I → L ⊗[K] A} {v : J → L ⊗[K] A}
    (he : ∀ i j, up L (f (pair h i j)) = u i * v j)
    {x : I} (hx : origin L e (u x) = 1) (σ : L ≃ₐ[K] L) :
    (∀ i, permute σ (u i) = u i) ∧ ∀ j, permute σ (v j) = v j := by
  have hh (i j) : permute σ (u i) * permute σ (v j) = u i * v j := by
    rw [← map_mul,← he]
    change permute σ ((1:L) ⊗ₜ[K] _) = _
    rw [permute_tmul,map_one]
    rfl
  obtain ⟨τ,_,x',y',ht⟩ := traced h ((up (K := K) L).toRingHom.comp f) (u := u) (v := v) he
  obtain ⟨w,hu,hv⟩ := unit_ratio (U := fun i => permute σ (u i))
    (V := fun j => permute σ (v j)) (u := u) (v := v) hh ht
  obtain ⟨c,hc⟩ := hs _ w.isUnit
  have h1 : w = 1 := by
    have he' := congrArg (origin L e) (hu x)
    rw [origin_permute,map_mul,hx,map_one,mul_one,hc,(origin L e).commutes] at he'
    change (1 : L) = c at he'
    exact Units.ext (hc.trans (he' ▸ map_one _))
  subst w
  exact ⟨fun i => (hu i).trans (one_mul _),fun j => (hv j).trans (one_mul _)⟩

theorem galois_factors [IsGalois K L] (e : A →ₐ[K] K) (hs : ScalarUnits L (L ⊗[K] A))
    (h : I * J = 1) (f : R →+* A) {u : I → L ⊗[K] A} {v : J → L ⊗[K] A}
    (he : ∀ i j, up L (f (pair h i j)) = u i * v j) :
    ∃ (U : I → A) (V : J → A), ∀ i j, f (pair h i j) = U i * V j := by
  obtain ⟨x,y,hxy⟩ := pair_nonzero h
    ((origin L e).toRingHom.comp ((up (K := K) L).toRingHom.comp f))
  change origin L e (up L (f (pair h x y))) ≠ 0 at hxy
  rw [he,map_mul] at hxy
  let c := origin L e (u x)
  have hc : c ≠ 0 := left_ne_zero_of_mul hxy
  let U i := u i * algebraMap L (L ⊗[K] A) c⁻¹
  let V j := v j * algebraMap L (L ⊗[K] A) c
  have he' (i j) : up L (f (pair h i j)) = U i * V j := by
    dsimp only [U,V]
    rw [he,mul_mul_mul_comm,← map_mul,inv_mul_cancel₀ hc,map_one,mul_one]
  have hx : origin L e (U x) = 1 := by
    dsimp only [U]
    rw [map_mul,(origin L e).commutes]
    exact mul_inv_cancel₀ hc
  have hf := fixed_factors e hs h f he' hx
  have hu (i) : ∃ a : A, up L a = U i := ⟨_,fixed_one (U i) (fun σ => by
    rw [tensor_permute,(hf σ).1])⟩
  have hv (j) : ∃ a : A, up L a = V j := ⟨_,fixed_one (V j) (fun σ => by
    rw [tensor_permute,(hf σ).2])⟩
  choose u' hu' using hu
  choose v' hv' using hv
  exact ⟨u',v',fun i j => up_injective (K := K) (A := A) L (by rw [map_mul,hu',hv',he'])⟩

end PhaseTwo.ManuscriptPicard.Unipotent
