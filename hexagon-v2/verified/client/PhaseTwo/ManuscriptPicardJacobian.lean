import PhaseTwo.ManuscriptPicardConormalFibre
import CharTwo.SymbolFlag
import CharTwo.FixedAlgebras

/-! # Evaluating a matrix of derivatives on an affine group -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}
namespace Depth

open OrbitRank

variable {r : ℕ}

def Jacobian (χ : Fin r → A) (D : Fin r → Derivation K A A) : Matrix (Fin r) (Fin r) A :=
  Matrix.of fun i j => D j (χ i)

def FullRank (χ : Fin r → A) (x : A →ₐ[K] K) : Prop :=
  ∀ c : Fin r → K, ∃ v : tangentSpace x, ∀ i, v.val (χ i) = c i

theorem translate_derivation (x : G.Point K) (v : G.lie) (a : A) :
    x.eval (G.rightRegular.deriv v a) = (tangentTranslate x v).val a := by
  change x.eval (Bar.FiniteGroup.slice v.val.lin (G.Δ a)) = v.val.lin (Arc.leftPull x⁻¹ a)
  rw [Arc.leftPull,base_inv,inv_inv,Point.mul_eval]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,map_add,hs,ht,map_add,map_add]
  | tmul b c =>
    rw [Bar.FiniteGroup.slice_simple,productMap_apply_tmul]
    change x.eval (v.val.lin c • b) = v.val.lin (algebraMap K A (x.eval b) * c)
    rw [←Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem invertible_jacobian (G : AffineGroup K A) {χ : Fin r → A} {x : A →ₐ[K] K}
    (h : FullRank χ x) : ∃ D : Fin r → Derivation K A A, x (Jacobian χ D).det = 1 := by
  choose v hv using fun j : Fin r => h (fun i => if i = j then 1 else 0)
  let g : G.Point K := ⟨x⟩
  let D (j : Fin r) := G.rightRegular.deriv ((tangentTranslate g).symm (v j))
  have he : (Jacobian χ D).map x = 1 := by
    ext i j
    change g.eval (G.rightRegular.deriv _ (χ i)) = _
    rw [translate_derivation,LinearEquiv.apply_symm_apply,hv,Matrix.one_apply]
  refine ⟨D,?_⟩
  change x.toRingHom _ = 1
  rw [RingHom.map_det]
  change ((Jacobian χ D).map x).det = 1
  rw [he,Matrix.det_one]

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
