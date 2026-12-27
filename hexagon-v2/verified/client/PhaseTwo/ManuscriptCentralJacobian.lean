import PhaseTwo.ManuscriptCentralSmooth
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A Jacobian lifting test for a possibly disconnected closed subgroup

At the identity use an adjugate to clear denominators. Nakayama supplies
another factor to pass from the chosen generators to every equation.
-/
namespace PhaseTwo.ManuscriptCentral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : Ideal A}

theorem solve (sep : G.separating) (a : ι → A) (v : ι → G.lie)
    (ha : ∀ i, a i ∈ I) (hv : ∀ i j, G.jetCovector (a i) (v j) = if i = j then 1 else 0) :
    ∃ (u : A) (D : A →ₗ[K] A), G.ε u = 1 ∧
      (∀ b c, D (b*c) = b * D c + c * D b) ∧ (∀ b, D b ∈ I) ∧
      ∀ i, D (a i) = u * a i := by
  let M : Matrix ι ι A := Matrix.of fun i j => field G (v j) (a i)
  let t : ι → A := M.adjugate *ᵥ a
  have hM : G.ε.mapMatrix M = 1 := by
    ext i j
    change G.ε (field G (v j) (a i)) = _
    rw [field_counit sep,← G.jetCovector_apply,hv,Matrix.one_apply]
  have ht (i : ι) : t i ∈ I := by
    change ∑ j, M.adjugate i j * a j ∈ I
    exact I.sum_mem fun j _ => I.mul_mem_left _ (ha j)
  let D : A →ₗ[K] A := ∑ j, t j • field G (v j)
  have he (b : A) : D b = ∑ j, field G (v j) b * t j := by
    simp only [D,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  refine ⟨M.det,D,by rw [AlgHom.map_det,hM,Matrix.det_one],?_,?_,?_⟩
  · intro b c
    rw [he,he,he,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [field_product]; ring
  · intro b
    rw [he]
    exact I.sum_mem fun j _ => I.mul_mem_left _ (ht j)
  intro i
  rw [he]
  have h : M *ᵥ t = M.det • a := by
    rw [show t = _ from rfl,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  exact congrFun h i

omit [Fintype ι] [DecidableEq ι] in
theorem on_span {a : ι → A} {D : A →ₗ[K] A} {u : A}
    (ha : ∀ i, a i ∈ I) (hd : ∀ b c, D (b*c) = b * D c + c * D b) (hi : ∀ b, D b ∈ I)
    (h : ∀ i, D (a i) = u * a i) {b : A} (hb : b ∈ Ideal.span (Set.range a)) :
    b ∈ I ∧ D b - u*b ∈ I^2 := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨ha i,by rw [h,sub_self]; exact Submodule.zero_mem _⟩
  | zero => exact ⟨I.zero_mem,by simp⟩
  | add x y _ _ h₁ h₂ =>
    refine ⟨I.add_mem h₁.1 h₂.1,?_⟩
    rw [map_add,mul_add,add_sub_add_comm]
    exact (I^2).add_mem h₁.2 h₂.2
  | smul c x _ hx =>
    refine ⟨I.smul_mem c hx.1,?_⟩
    rw [smul_eq_mul,hd,show c*D x+x*D c-u*(c*x) = c*(D x-u*x)+x*D c by ring]
    refine (I^2).add_mem ((I^2).mul_mem_left _ hx.2) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul hx.1 (hi c)

theorem jacobian [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)
    (U : G.SubgroupEquations) (a : ι → A) (v : ι → G.lie)
    (ha : ∀ i, a i ∈ U.ideal)
    (hv : ∀ i j, G.jetCovector (a i) (v j) = if i = j then 1 else 0)
    (hl : U.ideal ≤ Ideal.span (Set.range a) ⊔ G.m * U.ideal) :
    U.scheme.Smooth := by
  let := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := G.m) (IsNoetherian.noetherian U.ideal) le_rfl hl
  have h1 : G.ε r = 1 := by
    have h0 := (G.mem_m _).mp hr
    rwa [map_sub,map_one,sub_eq_zero] at h0
  obtain ⟨u,D,hu,hd,hi,h⟩ := solve (G.separating_of_smooth s) a v ha hv
  suffices hv : u*r ∈ good K U.ideal by
    intro R S _ _ _ _ p
    exact smooth s U hv (by rw [map_mul,hu,h1,one_mul]; exact one_ne_zero) p
  refine ⟨r • D,fun b c => ?_,fun b => U.ideal.smul_mem _ (hi b),fun b hb => ?_⟩
  · simp only [LinearMap.smul_apply,smul_eq_mul,hd]
    ring
  have h₂ : r*b ∈ Ideal.span (Set.range a) := hr' (Submodule.smul_mem_pointwise_smul b r _ hb)
  have h₃ := (on_span ha hd hi h h₂).2
  rw [hd] at h₃
  rw [LinearMap.smul_apply,smul_eq_mul,mul_assoc]
  rw [add_sub_right_comm] at h₃
  suffices b * D r ∈ U.ideal^2 from (U.ideal^2).add_mem_iff_left this |>.mp h₃
  rw [pow_two]
  exact Ideal.mul_mem_mul hb (hi r)

end
end PhaseTwo.ManuscriptCentral
