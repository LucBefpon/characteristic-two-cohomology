import PhaseTwo.ParityLeviCell
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Polynomial matrix coefficients for an inverse on its image

Cramer's rule in the form adj(B) B = det(B) I holds on all points,
including the singular ones. This lets us clear a denominator without
assuming that a product factorization is unique, or even open.
-/
namespace PhaseTwo.Parity.Levi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.Symbol
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {M : AffineGroup K B}
    {ι : M.Hom G} {r : ℕ} {T : G.Torus r} {η : CharTwo.Lattice r}

variable {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

omit [Module.Finite K V] in
theorem cramer_value {I : Type} [DecidableEq I] [Fintype I] (b : Module.Basis I K V)
    (L : Module.End K V) (w : V) :
    Matrix.cramer (LinearMap.toMatrix b b L) (b.repr (L w)) =
      LinearMap.det L • (b.repr w : I → K) := by
  rw [← LinearMap.toMatrix_mulVec_repr b b L w,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    LinearMap.det_toMatrix]

theorem regular_inverse (L : G.Point K → Module.End K V)
    (hL : ∀ (f : V →ₗ[K] K) (x : V), ∃ a : A, ∀ g : G.Point K, g.eval a = f (L g x))
    (f : V →ₗ[K] K) (x : V) :
    ∃ z d : A, (∀ g : G.Point K, g.eval d = LinearMap.det (L g)) ∧
      ∀ (g : G.Point K) (w : V), L g w = x → g.eval z = g.eval d * f w := by
  let I := Fin (Module.finrank K V)
  let b : Module.Basis I K V := Module.finBasis K V
  choose c hc using fun i j : I => hL (b.coord i) (b j)
  let C : Matrix I I A := Matrix.of c
  have hC (g : G.Point K) : C.map g.eval = LinearMap.toMatrix b b (L g) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact hc i j g
  have hd (g : G.Point K) : g.eval C.det = LinearMap.det (L g) := by
    rw [AlgHom.map_det]
    change (C.map g.eval).det = _
    rw [hC,LinearMap.det_toMatrix]
  let u : I → A := fun i => algebraMap K A (b.repr x i)
  refine ⟨∑ i, Matrix.cramer C u i * algebraMap K A (f (b i)),C.det,hd,?_⟩
  intro g w he
  have hu : g.eval ∘ u = (b.repr (L g w) : I → K) := by
    funext i
    rw [he,Function.comp_apply]
    exact (g.eval.commutes _).trans (Algebra.algebraMap_self_apply _)
  have hz (i : I) : g.eval (Matrix.cramer C u i) = g.eval C.det * (b.repr w i) := by
    rw [Matrix.cramer_apply,AlgHom.map_det]
    change ((C.updateCol i u).map g.eval).det = _
    rw [Matrix.map_updateCol,hC,hu,← Matrix.cramer_apply,cramer_value,hd]
    rfl
  rw [map_sum]
  calc
    _ = g.eval C.det * f (∑ i, b.repr w i • b i) := by
      rw [map_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul,hz,g.eval.commutes,Algebra.algebraMap_self_apply,map_smul,
        smul_eq_mul,mul_assoc]
    _ = _ := by rw [b.sum_repr]

end
end PhaseTwo.Parity.Levi
