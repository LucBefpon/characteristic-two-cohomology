import PhaseTwo.SpanBilateral

/-! # A square root of the two-variable principal-minor product -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC


open scoped TensorProduct
open Algebra.TensorProduct
variable {f : A}

def defect (f : A) (x y : G.Point K) : K :=
  (x*y).eval f * x.eval f * y.eval f

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem defect_expansion (G : AffineGroup K A) (f : A) :
    ∃ (S : Finset (A × A)) (u v : A × A → A), ∀ x y : G.Point K,
      defect f x y = ∑ i ∈ S, x.eval (u i) * y.eval (v i) := by
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (G.Δ f)
  refine ⟨S,fun i => i.1*f,fun i => i.2*f,fun x y => ?_⟩
  rw [defect,Point.mul_eval,hS,map_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [productMap_apply_tmul,map_mul,map_mul]
  ring

omit [Algebra.FiniteType K A] in
theorem square_projection (K A : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] : ∃ P : A →ₗ[K] A, (∀ x, P (x^2) = x^2) ∧
      ∀ x, ∃ u, u^2 = P x := by
  let V := (squares K A).toSubmodule
  obtain ⟨W,hW⟩ := V.exists_isCompl
  exact ⟨V.projection W hW,fun x =>
    Submodule.projection_apply_of_mem_left hW (sq_mem K x),fun x =>
    (mem_squares_iff _).mp (Submodule.projection_apply_mem hW x)⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem project_slice {ι : Type} (S : Finset ι) (u : ι → A) (c : ι → K)
    (P : A →ₗ[K] A) (hP : ∀ x, P (x^2) = x^2) (sep : G.separating)
    {r : A} (hr : ∀ x : G.Point K, (x.eval r)^2 = ∑ i ∈ S, x.eval (u i)*c i)
    (x : G.Point K) : ∑ i ∈ S, x.eval (u i)*c i = ∑ i ∈ S, x.eval (P (u i))*c i := by
  have he : r^2 = ∑ i ∈ S, c i • u i := by
    apply sep
    intro z
    rw [map_pow,hr,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have h := hP r
  rw [he,map_sum] at h
  simp only [map_smul] at h
  have hx := congrArg x.eval h
  simp only [map_sum,map_smul,smul_eq_mul] at hx
  simpa only [mul_comm] using hx.symm

omit [Algebra.FiniteType K A] in
theorem square_defect (sep : G.separating) (hr : RightSquares G f) (hl : LeftSquares G f) :
    ∃ (S : Finset (A × A)) (u v : A × A → A), ∀ x y : G.Point K,
      defect f x y = (∑ i ∈ S, x.eval (u i) * y.eval (v i))^2 := by
  obtain ⟨P,hP,hR⟩ := square_projection K A
  choose q hq using hR
  obtain ⟨S,u,v,h⟩ := defect_expansion G f
  have h₁ (x y : G.Point K) :
      defect f x y = ∑ i ∈ S, x.eval (P (u i)) * y.eval (v i) := by
    obtain ⟨z,hz⟩ := hr y
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (y.eval f) (by decide : 0 < 2)
    rw [h]
    apply project_slice S u (fun i => y.eval (v i)) P hP sep (r := c • z)
    intro g
    rw [← h,defect,map_smul,smul_eq_mul,mul_pow,hc,← map_pow,← hz,map_mul,
      ← G.regular_apply f (g*y),← G.regular_right,mul_comm]
    rfl
  have h₂ (x y : G.Point K) :
      defect f x y = ∑ i ∈ S, x.eval (P (u i)) * y.eval (P (v i)) := by
    obtain ⟨z,hz⟩ := hl x⁻¹
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (x.eval f) (by decide : 0 < 2)
    have hh (g : G.Point K) : (g.eval (c • z))^2 =
        ∑ i ∈ S, g.eval (v i) * x.eval (P (u i)) := by
      simp_rw [mul_comm (g.eval _)]
      rw [← h₁,defect,map_smul,smul_eq_mul,mul_pow,hc,← map_pow,← hz,map_mul,
        ← G.regular_apply (G.regularL _ _),G.regular_left,inv_inv,G.regular_apply]
      ring
    rw [h₁]
    simpa only [mul_comm] using project_slice S v (fun i => x.eval (P (u i))) P hP sep hh y
  refine ⟨S,q ∘ u,q ∘ v,fun x y => ?_⟩
  rw [h₂,CharTwo.sum_sq]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Function.comp_apply,Function.comp_apply,mul_pow,← map_pow,← map_pow,hq,hq]

end
end PhaseTwo.Span
