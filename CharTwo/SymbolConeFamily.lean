import CharTwo.SymbolConeRatio

/-!
# A regular family in a projective cone avoiding a hyperplane

A family parametrized by an irreducible affine variety is constant
in projective space when its entire closed cone avoids a hyperplane.
-/
namespace CharTwo.Projective
open Polynomial
noncomputable section
set_option autoImplicit false

variable {K R V : Type} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] {D : Set V} {z : (R →ₐ[K] K) → V}

namespace Family

def line (z : (R →ₐ[K] K) → V) (u : R[X] →ₐ[K] K) : V :=
  u X • z (u.comp CAlgHom)

theorem line_family (h : Family z) : Family (line z) := by
  intro e
  obtain ⟨a,ha⟩ := h e
  refine ⟨X*C a,fun u => ?_⟩
  rw [map_mul,line,map_smul,smul_eq_mul,← ha]
  rfl

variable [IsDomain R] [IsAlgClosed K] [Algebra.FiniteType K R]

theorem ray (h : Family z) (hz : ∀ u : R →ₐ[K] K, ∀ c : K, c • z u ∈ D)
    {L : Type} [Field L] [Algebra K L] (j : R →ₐ[K] L) (t : L) :
    ∃ p : pol K V →ₐ[K] L, vanish K D ≤ RingHom.ker p ∧
      ∀ e : V →ₗ[K] K, p (coord e) = j (h.pull (coord e)) * t := by
  let : Algebra.FiniteType K R[X] := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K R) (inferInstance : Algebra.FiniteType R R[X])
  let k := eval₂AlgHom j t (fun _ => Commute.all _ _)
  refine ⟨k.comp h.line_family.pull,fun f hf => ?_,fun e => ?_⟩
  · have he : f ∈ RingHom.ker h.line_family.pull := by
      rw [h.line_family.kernel,mem_vanish]
      rintro _ ⟨u,rfl⟩
      exact mem_vanish.mp hf _ (hz _ _)
    exact RingHom.mem_ker.mpr (by rw [AlgHom.comp_apply,RingHom.mem_ker.mp he,map_zero])
  · have he : h.line_family.pull (coord e) = C (h.pull (coord e)) * X := by
      apply test_eq K
      intro u
      rw [h.line_family.apply,map_mul]
      change e (u X • z (u.comp CAlgHom)) = u.comp CAlgHom (h.pull (coord e)) * u X
      rw [h.apply,map_smul,smul_eq_mul,mul_comm]
      rfl
    rw [AlgHom.comp_apply,he,map_mul]
    dsimp only [k]
    rw [eval₂AlgHom_apply,eval₂AlgHom_apply,eval₂_C,eval₂_X]
    rfl

theorem scalar_chart [Module.Finite K V] (h : Family z) (hD : Closed K D)
    (hz : ∀ u : R →ₐ[K] K, ∀ c : K, c • z u ∈ D)
    {e : V →ₗ[K] K} (he : ∀ x ∈ D, e x = 0 → x = 0)
    {u₀ : R →ₐ[K] K} (hu : e (z u₀) ≠ 0) (f : V →ₗ[K] K) :
    ∃ c : K, ∀ u, f (z u) = c * e (z u) := by
  let L := FractionRing R
  let j := IsScalarTower.toAlgHom K R L
  let r := j.toLinearMap.comp (h.pull.toLinearMap.comp coords)
  have hj : Function.Injective j := IsFractionRing.injective R L
  have hr : r e ≠ 0 := by
    change j (h.pull (coord e)) ≠ 0
    rw [map_ne_zero_iff j hj]
    intro hz
    apply hu
    change (coord e).val (z u₀) = 0
    rw [← h.apply,hz,map_zero]
  obtain ⟨c,hc⟩ := hD.ratio he r hr (h.ray hz j) f
  have heq : h.pull (coord f) = algebraMap K R c * h.pull (coord e) := by
    apply hj
    rw [map_mul,AlgHom.commutes,hc]
    exact (div_mul_cancel₀ _ hr).symm
  refine ⟨c,fun u => ?_⟩
  have h' := congrArg u heq
  rw [map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply,h.apply,h.apply] at h'
  exact h'

theorem proportional [Module.Finite K V] (h : Family z) (hD : Closed K D)
    (hz : ∀ u : R →ₐ[K] K, ∀ c : K, c • z u ∈ D)
    {e : V →ₗ[K] K} (he : ∀ x ∈ D, e x = 0 → x = 0)
    {u₀ : R →ₐ[K] K} (hu : z u₀ ≠ 0) (u : R →ₐ[K] K) : ∃ c : K, z u = c • z u₀ := by
  have hn : e (z u₀) ≠ 0 := fun hh => hu (he _ (by simpa only [one_smul] using hz u₀ 1) hh)
  refine ⟨e (z u) / e (z u₀),sub_eq_zero.mp
    ((Module.forall_dual_apply_eq_zero_iff K _).mp fun f => ?_)⟩
  obtain ⟨c,hc⟩ := h.scalar_chart hD hz he hn f
  rw [map_sub,map_smul,smul_eq_mul,hc,hc,mul_left_comm,div_mul_cancel₀ _ hn,sub_self]

end Family
end
end CharTwo.Projective
