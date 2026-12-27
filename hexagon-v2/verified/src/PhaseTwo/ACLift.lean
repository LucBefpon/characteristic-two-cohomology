import PhaseTwo.ACSystem

/-!
# Infinitesimal detection over nilpotent extensions and on polynomial paths
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo.Geometric

variable {K A R U : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} [CommRing R] [Algebra K R] [CommRing U] [Algebra K U]
open Polynomial
variable {p : Generators G} {x : G.Point R}

/-- A functional killing the defining coefficients in the first missing
order would be a nonzero tangent vector invisible to all tests. -/
theorem Generators.Detects.double (h : p.Detects) (hx : p.Kernel x)
    {I : Ideal R} (he : reduce I x = reduce I (1 : G.Point R)) :
    reduce (I^2) x = reduce (I^2) (1 : G.Point R) := by
  let D := (reduce (I^2) x).eval.toLinearMap -
    (reduce (I^2) (1 : G.Point R)).eval.toLinearMap
  let B := D.ker
  have hB (a : A) : a ∈ B ↔ x.eval a - (1 : G.Point R).eval a ∈ I^2 := by
    change (reduce (I^2) x).eval a - (reduce (I^2) (1 : G.Point R)).eval a = 0 ↔ _
    rw [sub_eq_zero]
    exact Ideal.Quotient.eq
  have hsc (z : K) : algebraMap K A z ∈ B := (hB _).mpr (by simp)
  have hp (a b : A) (ha : G.ε a = 0) (hb : G.ε b = 0) : a*b ∈ B := by
    have h' := reduce_eq.mp he a
    have h'' := reduce_eq.mp he b
    rw [Point.one_eval,ha,map_zero,sub_zero] at h'
    rw [Point.one_eval,hb,map_zero,sub_zero] at h''
    rw [hB,map_mul,Point.one_eval,map_mul,ha,zero_mul,map_zero,sub_zero,pow_two]
    exact Ideal.mul_mem_mul h' h''
  apply reduce_eq.mpr
  intro a
  apply (hB a).mp
  by_contra hn
  obtain ⟨f,hf,hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have kill : ∀ b ∈ B, f b = 0 := by
    intro b hb
    have hm : f b ∈ Submodule.map f B := ⟨b,hb,rfl⟩
    rwa [hg,Submodule.mem_bot] at hm
  have ht : (f : G.Dual) ∈ G.lie := by
    intro b c
    have hl := kill _ (hp (b - algebraMap K A (G.ε b)) (c - algebraMap K A (G.ε c))
      (by simp) (by simp))
    rw [sub_mul,mul_sub,mul_sub,mul_comm b (algebraMap K A (G.ε c)),
      ← map_mul,map_sub,map_sub,map_sub,kill _ (hsc _),
      ← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hl
    change f (b*c) = G.ε b * f c + G.ε c * f b
    rw [sub_zero,sub_eq_zero,sub_eq_iff_eq_add] at hl
    exact hl
  have hz : (⟨f,ht⟩ : G.lie) = 0 := by
    apply h
    · intro b hb
      exact kill _ ((hB b).mpr (by rw [hx.1 b hb,sub_self]; exact Ideal.zero_mem _))
    · intro u hu i
      have hc : x.eval (u i) = (1 : G.Point R).eval (u i) := congrFun (hx.2 u hu) i
      exact kill _ ((hB _).mpr (by rw [hc,sub_self]; exact Ideal.zero_mem _))
  exact hf (congrArg (fun z : G.lie => z.val.lin a) hz)

theorem Generators.Detects.powers (h : p.Detects) (hx : p.Kernel x)
    {I : Ideal R} (he : reduce I x = reduce I (1 : G.Point R)) (n : ℕ) :
    reduce (I^(2^n : ℕ)) x = reduce (I^(2^n : ℕ)) (1 : G.Point R) := by
  induction n with
  | zero => rw [pow_zero,pow_one]; exact he
  | succ n ih =>
    rw [pow_succ 2 n,pow_mul]
    exact h.double hx ih

theorem Generators.Detects.nil [Algebra.FiniteType K A] (h : p.Detects) (hx : p.Kernel x)
    (he : reduce (nilradical R) x = 1) : x = 1 := by
  obtain ⟨I,_,⟨n,hn⟩,he⟩ := finite_differences (he.trans (map_one _).symm)
  exact reduce_bot (by rw [← hn]; exact h.powers hx he n)

def atScalar (K : Type) [Field K] {R : Type} [CommRing R] [Algebra K R] (z : R) :
    R[X] →ₐ[K] R := (Polynomial.aeval z).restrictScalars K

theorem atScalar_apply (z : R) (f : R[X]) : atScalar K z f = f.eval z :=
  Polynomial.coe_aeval_eq_eval z ▸ rfl

theorem Generators.Detects.curve (h : p.Detects) {g : G.Point R[X]} (hg : p.Kernel g)
    (hzero : Point.extend (atScalar K (0:R)) g = 1) : g = 1 := by
  let I : Ideal R[X] := Ideal.span {X}
  have hstart : reduce I g = reduce I (1 : G.Point R[X]) := by
    apply reduce_eq.mpr
    intro a
    rw [Ideal.mem_span_singleton,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,
      ← atScalar_apply (K := K),← Point.extend_eval,hzero,← atScalar_apply (K := K),
      ← Point.extend_eval,map_one,sub_self]
  apply Point.ext
  apply AlgHom.ext
  intro a
  apply sub_eq_zero.mp
  ext n
  have hp := reduce_eq.mp (h.powers hg hstart n) a
  unfold I at hp
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hp
  rw [coeff_zero]
  exact (X_pow_dvd_iff.mp hp) n Nat.lt_two_pow_self

end
end CharTwo.PhaseTwo.AC
