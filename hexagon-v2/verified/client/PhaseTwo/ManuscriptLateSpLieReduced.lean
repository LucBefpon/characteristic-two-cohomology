import PhaseTwo.ManuscriptLateSpTangent

/-! # Theorem 12.6, reducedness of the original restricted square equations

Use the dual-number criterion in the universal matrix ring, then
factor the universal point of the Lie scheme through that test ring.
No reducedness is assumed for the latter point.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open scoped TensorProduct
variable [Algebra K R]
open Symplectic (lieIdeal value)
attribute [local instance] finite
variable [CharP K 2]

theorem matrix_equations (p : (group K n).Q →ₐ[K] R) :
    (group K n).polyD.equations ≤ RingHom.ker p ↔
      lieIdeal (sympJ K n) ≤ RingHom.ker (evalMatrix (K := K) (tangent ((group K n).vector p))) := by
  rw [vector_equations,Symplectic.lie_test,Symplectic.standard_form,value,variableMatrix_eval,
    ← tangent_conv]
  have hd := (group K n).vector_derives p
  have he : tangent (0 : Coord K n →ₗ[K] R) = 0 := rfl
  constructor
  · intro h
    rw [h,he]
    refine ⟨(dual_form K _).mp ?_,rfl⟩
    rw [← tangent_dual hd]
    exact (points K n _ _).property
  rintro ⟨_,h⟩
  exact tangent_ext hd.restricted_square ((group K n).tangentVectors R).zero_mem (h.trans he.symm)

theorem matrix_lift (x : MatPoly (Letter n) K →ₐ[K] R)
    (hx : lieIdeal (sympJ K n) ≤ RingHom.ker x) :
    ∃ p : (group K n).Q →ₐ[K] R, (group K n).polyD.equations ≤ RingHom.ker p ∧
      tangent ((group K n).vector p) = value x := by
  have hf := ((Symplectic.lie_test _ x).mp hx).1
  rw [Symplectic.standard_form] at hf
  let y : Mat n (Trunc R 2) := ⟨identityPlus (value x),(dual_form K _).mpr hf⟩
  let g := (points K n (Trunc R 2)).symm y
  have hg : (points K n (Trunc R 2) g).val = identityPlus (value x) :=
    congrArg Subtype.val ((points K n _).apply_symm_apply y)
  have ho : Point.extend (DualTest.origin K R) g = 1 := by
    apply (points K n R).injective
    rw [map_one]
    apply Subtype.ext
    change (points K n (Trunc R 2) g).val.map (DualTest.origin K R) = 1
    rw [hg,origin_identityPlus]
  have hd := slope_derives g
  rw [ho] at hd
  let p := (group K n).ofVector ((DualTest.slope K R).comp g.eval.toLinearMap)
  have hp : tangent ((group K n).vector p) = value x := by
    rw [show (group K n).vector p = _ from (group K n).vector_ofVector hd]
    change (points K n (Trunc R 2) g).val.map (DualTest.slope K R) = _
    rw [hg,slope_identityPlus]
  refine ⟨p,?_,hp⟩
  rw [matrix_equations,hp]
  have hu : evalMatrix (K := K) (value x) = x := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    rw [evalMatrix_X]
    rfl
  rw [hu]
  exact hx

theorem lie_reduced (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    IsReduced ((group K n).Q ⧸ (group K n).polyD.equations) := by
  let G := group K n
  let q := Ideal.Quotient.mkₐ K (lieIdeal (sympJ K n))
  let u := Ideal.Quotient.mkₐ K G.polyD.equations
  obtain ⟨p,hp,he⟩ := matrix_lift q (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  let f := Ideal.Quotient.liftₐ G.polyD.equations p (fun _ h => hp h)
  let X := tangent (G.vector u)
  have hx : lieIdeal (sympJ K n) ≤ RingHom.ker (evalMatrix (K := K) X) :=
    (matrix_equations u).mp (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  let r := Ideal.Quotient.liftₐ (lieIdeal (sympJ K n)) (evalMatrix (K := K) X) (fun _ h => hx h)
  have hr : r.comp p = u := by
    apply G.vector_injective
    apply tangent_ext (G.vector_derives _) (G.vector_derives _)
    change (tangent ((group K n).vector p)).map r = X
    rw [he]
    ext i j
    exact evalMatrix_X (K := K) X i j
  have hl : Function.LeftInverse r f := by
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K G.polyD.equations z
    exact DFunLike.congr_fun hr a
  let := (Minors.standard_reduced K n).1
  exact isReduced_of_injective f hl.injective
end
end PhaseTwo.ManuscriptLate.Sp
