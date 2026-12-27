import PhaseTwo.ManuscriptSpringerEtale
import PhaseTwo.ManuscriptEarlyFormsCharts

/-!
# A principal neighborhood of a system of smooth group parameters
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

namespace Rational
open OrbitRank MvPolynomial PhaseTwo.SeparablePoint PhaseTwo.Rep PhaseTwo.Multiplicity PhaseTwo.Manuscript.Forms

def values (x : A →ₐ[K] K) (v : Fin n → A) : tangentSpace x →ₗ[K] (Fin n → K) where
  toFun w i := w.val (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem values_iff (x : A →ₐ[K] K) (v : Fin n → A) :
    Function.Bijective (differential (aeval v) x) ↔ Function.Bijective (values x v) := by
  let b := Pi.basisFun K (Fin n)
  let q := x.comp (aeval v)
  have hb : Function.Bijective (fun d : tangentSpace q => fun i => d.val (X i)) :=
    (Function.Bijective.of_comp_iff' b.equivFun.symm.bijective _).mp (coordDir_bijective b q)
  rw [← Function.Bijective.of_comp_iff' hb]
  have he : (fun d : tangentSpace q => fun i => d.val (X i)) ∘ differential (aeval v) x =
      values x v := by
    funext w i
    change (differential (aeval v) x w).val (X i) = w.val (v i)
    rw [differential_apply,aeval_X]
  rw [he]

variable [Algebra.FiniteType K A]

omit [Algebra.FiniteType K A] in
theorem transport {M : Type*} {N : Type*} {U : Type*} {V : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K U]
    (e : U ≃ₗ[K] M) (f : U ≃ₗ[K] N) (a : M →ₗ[K] V) (b : N →ₗ[K] V)
    (ha : Function.Bijective a) (hb : Function.Surjective b) : Function.Bijective b := by
  let : Module.Finite K N := Module.Finite.of_surjective f.toLinearMap f.surjective
  let : Module.Finite K V := Module.Finite.of_surjective b hb
  have eq := ((f.symm.trans e).trans (LinearEquiv.ofBijective a ha)).finrank_eq
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr hb,hb⟩

theorem values_bijective (x y : G.Point K) (v : Fin n → A)
    (h : Function.Bijective (values x.eval v)) (hr : FullRank v y.eval) :
    Function.Bijective (values y.eval v) := by
  let := finiteLie G
  have ho : Function.Surjective (values y.eval v) := by
    intro c
    obtain ⟨z,hz⟩ := hr c
    exact ⟨z,funext hz⟩
  exact transport (K := K) (U := G.lie) (M := tangentSpace x.eval) (N := tangentSpace y.eval) (V := Fin n → K)
    (tangentTranslate x) (tangentTranslate y) (values x.eval v) (values y.eval v) h ho

theorem params_open (x : G.Point K) (v : Fin n → A)
    (hb : Function.Bijective (differential (aeval v) x.eval)) :
    ∃ t : A, x.eval t = 1 ∧ ∀ y : G.Point K, y.eval t ≠ 0 →
      Function.Bijective (differential (aeval v) y.eval) := by
  have h := (values_iff x.eval v).mp hb
  have hf : FullRank v x.eval := fun c => by
    obtain ⟨z,hz⟩ := h.surjective c
    exact ⟨z,congrFun hz⟩
  obtain ⟨D,hD⟩ := invertible_jacobian G hf
  refine ⟨_,hD,fun y hy => (values_iff y.eval v).mpr ?_⟩
  exact values_bijective x y v h (nonsingular (χ := v) (x := y.eval) D hy)

end Rational

end
end PhaseTwo.ManuscriptSpringer
