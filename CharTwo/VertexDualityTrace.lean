import CharTwo.VertexDualityConcentration

/-!
# The initial Ext calculation from a perfect multiplication pairing

Dual bases for a relative trace simultaneously give projective lifting
and the identification Hom over P from T to P with a copy of T.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}

structure Trace (P T B : Type) [CommRing P] [CommRing T] [Algebra P T] [Fintype B] where
  tr : T →ₗ[P] P
  v : B → T
  u : B → T
  recover : ∀ t, ∑ b, tr (u b*t) • v b = t

namespace Trace
variable {B : Type} [Fintype B] (J : Trace P T B)

theorem detect (t : T) (h : ∀ a, J.tr (t*a) = 0) : t = 0 := by
  conv_lhs => rw [←J.recover t]
  exact Finset.sum_eq_zero fun i _ => by rw [mul_comm,h,zero_smul]

theorem represents (f : T →ₗ[P] P) : ∃ t, ∀ a, f a = J.tr (t*a) := by
  refine ⟨∑ b, f (J.v b) • J.u b,fun a => ?_⟩
  conv_lhs => rw [←J.recover a,map_sum]
  rw [Finset.sum_mul,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_mul_assoc,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

def lift {M : Type} [AddCommGroup M] [Module P M] (f : B → M) : T →ₗ[P] M where
  toFun t := ∑ b, J.tr (J.u b*t) • f b
  map_add' _ _ := by simp only [mul_add,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [mul_smul_comm,map_smul,RingHom.id_apply,smul_assoc,Finset.smul_sum]

variable [CharP K 2]

include J in
theorem exact (z : Hom K P T (n+1)) (hz : homD K P T (n+1) z = 0) :
    ∃ y : Hom K P T n, homD K P T n y = z := by
  have h (b : B) : z (J.v b) ∈ (differential K P n).range := by
    rw [Canonical.exact,LinearMap.mem_ker]
    exact LinearMap.congr_fun hz (J.v b)
  choose y hy using fun b => LinearMap.mem_range.mp (h b)
  refine ⟨J.lift y,LinearMap.ext fun a => ?_⟩
  change differential K P n (∑ b, J.tr (J.u b*a) • y b) = z a
  conv_rhs => rw [←J.recover a]
  simp only [map_sum,map_smul,hy]

def start (K : Type) [Field K] [Algebra K P] : Hom K P T 1 :=
  (differential K P 0).comp J.tr

theorem initial (q : ι → T) : Top q ∅ (J.start K) where
  closed := ⟨by simp [Kills],LinearMap.ext fun a => square K P 0 (J.tr a)⟩
  onto x hx := by
    obtain ⟨y,rfl⟩ := J.exact x hx.2
    obtain ⟨t,ht⟩ := J.represents y
    exact ⟨t,boundary_initial.mpr (sub_eq_zero.mpr
      (LinearMap.ext fun a => congrArg (differential K P 0) (ht a)))⟩
  kernel t := by
    rw [boundary_initial,ideal_empty,Submodule.mem_bot]
    refine ⟨fun he => J.detect t fun a => start_injective K P ?_,fun he => ?_⟩
    · exact (LinearMap.congr_fun he a).trans (map_zero (differential K P 0)).symm
    rw [he]
    exact LinearMap.ext fun a => by rw [act_apply,zero_mul,map_zero];rfl
  other k hk x hx := by
    obtain ⟨b,hb⟩ := J.exact x hx.2
    exact ⟨b,fun e => False.elim (hk e),by simp [Kills],hb⟩

end Trace
end
end CharTwo.Canonical.Ambient
