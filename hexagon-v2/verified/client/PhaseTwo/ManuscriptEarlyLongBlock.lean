import PhaseTwo.RepRootDerivative
import PhaseTwo.ManuscriptEarlyLongToSlice

/-! # Correction data for one partner, allowing a vanishing coroot -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Stabilization
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {W J I : Type} [AddCommGroup W] [Module K W] [Fintype J] [Fintype I]
    {P : Law K W J} {y : G.lie} {hy : G.rsq y = 0}

open scoped Classical

structure Block (G : AffineGroup K A) (W : Type) [AddCommGroup W] [Module K W] where
  F : G.lie
  E : G.lie
  lower : W →ₗ[K] G.lie
  upper : W →ₗ[K] G.lie
  b : W →ₗ[K] K
  γ : G.lie →ₗ[K] K

namespace Block

variable (B : Block G W)

def H := G.model.ad B.F B.E
def L (w : W) := B.F + B.lower w
def U (w : W) := B.E + B.upper w

def readH : G.lie →ₗ[K] K :=
  if h : B.H = 0 then 0 else (Module.Projective.exists_dual_eq_one K h).choose

def den (w : W) := 1 + B.readH (G.model.ad (B.L w) (B.U w) - B.H)
def num (m : W →ₗ[K] G.lie) (w : W) := B.b w + B.γ (G.rsq (m w))

def part : W →ₗ[K] G.lie :=
  B.lower + (LinearMap.toSpanSingleton K G.lie B.E).comp B.b

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem part_apply (w : W) : B.part w = B.lower w + B.b w • B.E := rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem L_zero : B.L 0 = B.F := by rw [L,map_zero,add_zero]
omit [CharP K 2] [Algebra.FiniteType K A] in
theorem U_zero : B.U 0 = B.E := by rw [U,map_zero,add_zero]
theorem den_zero : B.den 0 = 1 := by rw [den,L_zero,U_zero,H,sub_self,map_zero,add_zero]
omit [Algebra.FiniteType K A] in
theorem num_zero (m : W →ₗ[K] G.lie) : B.num m 0 = 0 := by
  rw [num,map_zero,map_zero,G.local_rsq_zero,map_zero,zero_add]

theorem readH_mem (x : G.lie) (hx : x ∈ K ∙ B.H) : B.readH x • B.H = x := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  by_cases h : B.H = 0
  · rw [h,smul_zero,smul_zero]
  rw [map_smul,readH,dite_eq_right h,(Module.Projective.exists_dual_eq_one K h).choose_spec,
    smul_eq_mul,mul_one]

theorem den_eq (w : W) (h : G.model.ad (B.L w) (B.U w) ∈ K ∙ B.H) :
    B.den w • B.H = G.model.ad (B.L w) (B.U w) := by
  rw [den,add_smul,one_smul,B.readH_mem _ (Submodule.sub_mem _ h
    (Submodule.mem_span_singleton_self _)),add_sub_cancel]

end Block

end
end PhaseTwo.Manuscript.Long
