import PhaseTwo.DLineCenterCriterion

/-! # Taking a tangent vector of a centralized subgroup on any test algebra -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}


open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Bar.FiniteGroup (slice_simple)

variable {B R : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {D : AffineGroup K B}

theorem slice_left (u : B →ₗ[K] K) (r : R) (x : R ⊗[K] B) :
    Bar.FiniteGroup.slice u ((includeLeft : R →ₐ[K] R ⊗[K] B) r * x) = r * Bar.FiniteGroup.slice u x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | tmul s b =>
    change Bar.FiniteGroup.slice u ((r ⊗ₜ[K] (1 : B)) * (s ⊗ₜ[K] b)) = _
    rw [tmul_mul_tmul,one_mul,slice_simple,slice_simple,mul_smul_comm]

theorem slice_conjugate (u : B →ₗ[K] K) (g : G.Point R) (p : G.Point (R ⊗[K] B)) :
    let y : G.Point (R ⊗[K] B) := Point.extend includeLeft g
    (Bar.FiniteGroup.slice u).comp (y * p * y⁻¹).eval.toLinearMap =
      G.adj g⁻¹ ((Bar.FiniteGroup.slice u).comp p.eval.toLinearMap) := by
  let i : R →ₐ[K] R ⊗[K] B := includeLeft
  have left (q : G.Point (R ⊗[K] B)) :
      (Bar.FiniteGroup.slice u).comp (Point.extend i g * q).eval.toLinearMap =
        G.conv g.eval.toLinearMap ((Bar.FiniteGroup.slice u).comp q.eval.toLinearMap) := by
    ext a
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Point.mul_eval,conv_apply]
    induction G.Δ a using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add,map_add,map_add,hs,ht]
    | tmul a b =>
      rw [productMap_apply_tmul,pair_tmul]
      exact slice_left _ _ _
  have right (q : G.Point (R ⊗[K] B)) :
      (Bar.FiniteGroup.slice u).comp (q * Point.extend i g⁻¹).eval.toLinearMap =
        G.conv ((Bar.FiniteGroup.slice u).comp q.eval.toLinearMap) g⁻¹.eval.toLinearMap := by
    ext a
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Point.mul_eval,conv_apply]
    induction G.Δ a using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add,map_add,map_add,hs,ht]
    | tmul a b =>
      rw [productMap_apply_tmul,pair_tmul,mul_comm,mul_comm _ (g⁻¹.eval.toLinearMap _)]
      exact slice_left _ _ _
  change (Bar.FiniteGroup.slice u).comp (Point.extend i g * p * (Point.extend i g)⁻¹).eval.toLinearMap = _
  rw [← map_inv,right,left,adj,inv_inv]

theorem Centralizes.tangent {f : D.Hom G} {U : G.SubgroupEquations} (h : Centralizes f U)
    (g : G.Point R) (hg : g ∈ U.points R) (v : D.lie) :
    G.adj g⁻¹ (G.scalarLie R (f.tangent v)) = G.scalarLie R (f.tangent v) := by
  let i : R →ₐ[K] R ⊗[K] B := includeLeft
  let p : D.Point (R ⊗[K] B) := ⟨includeRight⟩
  have he : (Bar.FiniteGroup.slice v.val.lin).comp (f.point p).eval.toLinearMap =
      G.scalarLie R (f.tangent v) := by
    ext a
    change Bar.FiniteGroup.slice v.val.lin ((1 : R) ⊗ₜ[K] f.pull a) = algebraMap K R (v.val.lin (f.pull a))
    rw [slice_simple,Algebra.smul_def,mul_one]
  have hc := h (R ⊗[K] B) _ (U.extend i g hg) p
  rw [← he,← slice_conjugate]
  exact congrArg (fun z : G.Point (R ⊗[K] B) => (Bar.FiniteGroup.slice v.val.lin).comp z.eval.toLinearMap) hc


end
end PhaseTwo.DLine
