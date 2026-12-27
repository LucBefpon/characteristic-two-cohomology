import PhaseTwo.ACFoldedWord

/-!
# Extracting the parity obstruction from the last column

The scaling of the first three coordinates makes the split quadratic
form on eight coordinates exactly the required equation up to the
nonzero multiplier ab.
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {R U : Type} [CommRing R] [CommRing U]

open _root_.PhaseTwo.Parity
open scoped TensorProduct
open Algebra.TensorProduct

variable {F : Type} [Field F] {a b : F}

theorem scaled_parameter [Algebra F R] {a : F} (ha : a ≠ 0) (x : R) :
    algebraMap F R a * (algebraMap F R a⁻¹ * x) = x := by
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]

theorem shear_relation [CharP F 2] [Algebra F R] (ha : a ≠ 0) (hb : b ≠ 0)
    (s : Fin 4 → R) (hs : threefold a b s = 0) :
    let e := algebraMap F R
    let P := e ((a*b)⁻¹) * s 0
    let Q := e b⁻¹ * s 1
    let Y := e a⁻¹ * s 2
    P = s 3 ^ 2 + e a * e b * P ^ 2 + e b * Q ^ 2 + e a * Y ^ 2 := by
  let e := algebraMap F R
  let P := e ((a*b)⁻¹) * s 0
  let Q := e b⁻¹ * s 1
  let Y := e a⁻¹ * s 2
  let H := s 3 ^ 2 + e a * e b * P ^ 2 + e b * Q ^ 2 + e a * Y ^ 2
  have hP : e a * e b * P = s 0 := by rw [← map_mul]; exact scaled_parameter (mul_ne_zero ha hb) _
  have hQ : e b * Q = s 1 := scaled_parameter hb _
  have hY : e a * Y = s 2 := scaled_parameter ha _
  change s 0 ^ 2 + e a * s 1 ^ 2 + e b * s 2 ^ 2 + e (a*b) * s 3 ^ 2 + s 0 = 0 at hs
  rw [← hP,← hQ,← hY,map_mul] at hs
  have he : P + H = 0 := by
    rw [← scaled_parameter (mul_ne_zero ha hb) (P + H),mul_left_comm]
    change e _ * (e _ * (P + H)) = 0
    rw [map_mul e a b]
    have h : e a * e b * (P + H) = 0 := by
      rw [← hs]
      unfold H
      ring
    rw [h,mul_zero]
  have h₂ : P + P = 0 := by
    rw [← two_mul,← show e 2 = (2 : R) from map_ofNat _ _,
      show (2 : F) = 0 from CharP.cast_eq_zero F 2,map_zero,zero_mul]
  exact add_left_cancel (h₂.trans he.symm)

theorem universal_shear [CharP F 2] (ha : a ≠ 0) (hb : b ≠ 0) :
    let e := algebraMap F (Three a b)
    let P := e ((a*b)⁻¹) * universal a b 0
    let Q := e b⁻¹ * universal a b 1
    let Y := e a⁻¹ * universal a b 2
    P = universal a b 3 ^ 2 + e a * e b * P ^ 2 + e b * Q ^ 2 + e a * Y ^ 2 :=
  shear_relation ha hb _ (universal_relation a b)

def firstFour [Algebra F R] (a b : F) (y : Vec R) : Fin 4 → R :=
  ![algebraMap F R (a*b) * y 0,algebraMap F R b * y 1,algebraMap F R a * y 2,y 3]

def secondFour [Algebra F R] (a b : F) (y : Vec R) : Fin 4 → R :=
  ![y 7 + algebraMap F R (a*b) * y 0,y 6 + algebraMap F R b * y 1,
    y 5 + algebraMap F R a * y 2,y 4 + y 3]

theorem quad_column [Algebra F R] [CharP F 2] (a b : F) (y : Vec R) :
    quad a b (firstFour a b y) (secondFour a b y) = algebraMap F R (a*b) * form y := by
  have h (x y : R) : x + (y + x) = y := by
    have h₂ : (2 : R) = 0 := by
      rw [← map_ofNat (algebraMap F R) 2,show (2 : F) = 0 from CharP.cast_eq_zero F 2,map_zero]
    rw [add_left_comm,← two_mul,h₂,zero_mul,add_zero]
  simp [quad,firstFour,secondFour,form,h]
  ring

variable {k A : Type} [Field k] [Algebra k F] [CommRing A] [Algebra k A]
    {M : AffineGroup k A}

theorem nonempty_test [CharP F 2] (ha : a ≠ 0) (hb : b ≠ 0)
    (f : Vec A) (hf : form f = 0) (x : M.Point (Three a b)) (hx : x^2 = 1)
    (hcol : (fun i => x.eval (f i)) =
      testColumn (algebraMap F (Three a b) a) (algebraMap F (Three a b) b)
        ((algebraMap F (Three a b) ((a*b)⁻¹)) * universal a b 0)
        ((algebraMap F (Three a b) b⁻¹) * universal a b 1)
        ((algebraMap F (Three a b) a⁻¹) * universal a b 2) (universal a b 3)) :
    Nonempty (Test M a b) := by
  let j : A →ₐ[k] F ⊗[k] A := includeRight
  let y := j ∘ f
  have hyv (i : Fin 8) : values F x (y i) = x.eval (f i) := by
    change values F x ((1 : F) ⊗ₜ[k] f i) = _
    rw [values_tmul,map_one,one_mul]
  have hy : form y = 0 := by
    rw [← j.map_zero,← hf]
    simp only [y,form,Function.comp_apply,map_mul,map_add]
    rfl
  have hcoeff (c : F) (i : Fin 8) : values F x (algebraMap F (F ⊗[k] A) c * y i) =
      algebraMap F (Three a b) c * x.eval (f i) := by
    rw [map_mul,AlgHom.commutes,hyv]
  refine ⟨⟨x,hx,firstFour a b y,secondFour a b y,by rw [quad_column,hy,mul_zero],?_,?_⟩⟩
  · intro i
    fin_cases i
    · exact (hcoeff (a*b) 0).trans ((congrArg ((algebraMap F (Three a b) (a*b)) * ·)
        (congrFun hcol 0)).trans (scaled_parameter (mul_ne_zero ha hb) _))
    · exact (hcoeff b 1).trans ((congrArg ((algebraMap F (Three a b) b) * ·)
        (congrFun hcol 1)).trans (scaled_parameter hb _))
    · exact (hcoeff a 2).trans ((congrArg ((algebraMap F (Three a b) a) * ·)
        (congrFun hcol 2)).trans (scaled_parameter ha _))
    · exact (hyv 3).trans (congrFun hcol 3)
  · have h₂ (z : Three a b) : z + z = 0 := by
      rw [← two_mul,← map_ofNat (algebraMap F (Three a b)) 2,
        show (2 : F) = 0 from CharP.cast_eq_zero F 2,map_zero,zero_mul]
    change values F x (y 7 + algebraMap F (F ⊗[k] A) (a*b) * y 0) = 1
    rw [map_add,hcoeff,hyv,congrFun hcol 7,congrFun hcol 0]
    let e := algebraMap F (Three a b)
    let P := e ((a*b)⁻¹) * universal a b 0
    change (1 + e a * e b * P) + e (a*b) * P = 1
    rw [map_mul,add_assoc,h₂,add_zero]

end
end CharTwo.PhaseTwo.AC
