import PhaseTwo.ManuscriptEmbeddingModelFinite

/-!
# A homogeneous integral equation for the conductor
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

open Polynomial

def Equation (a b : S) : Prop :=
  ∃ (n : ℕ) (c : ℕ → S), a^n = ∑ i ∈ Finset.range n, c i * a^i * b^(n-i)

theorem Equation.map {a b : S} (h : Equation a b) (f : S →+* R) :
    Equation (f a) (f b) := by
  obtain ⟨n,c,he⟩ := h
  refine ⟨n,f ∘ c,?_⟩
  simpa only [map_sum,map_pow,map_mul,Function.comp_apply] using congrArg f he

variable [IsDomain S] [Algebra S E] [IsFractionRing S E]
    {a b : S} {x : E}

omit [IsDomain S] in
theorem clear {n : ℕ} {c : ℕ → S} (hb : b ≠ 0)
    (he : x * algebraMap S E b = algebraMap S E a) :
    a ^ n = ∑ i ∈ Finset.range n, c i * a^i * b^(n-i) ↔
      x ^ n = ∑ i ∈ Finset.range n, algebraMap S E (c i) * x^i := by
  have hn := pow_ne_zero n ((map_ne_zero_iff (algebraMap S E) (IsFractionRing.injective S E)).mpr hb)
  conv_lhs => rw [←(IsFractionRing.injective S E).eq_iff,map_pow,←he,mul_pow,map_sum]
  conv_rhs => rw [←mul_left_inj' hn,Finset.sum_mul]
  have eq (i : ℕ) (hi : i ∈ Finset.range n) :
      algebraMap S E (c i * a^i * b^(n-i)) =
      algebraMap S E (c i) * x^i * algebraMap S E b^n := by
    rw [map_mul,map_mul,map_pow,map_pow,←he,mul_pow,←mul_assoc,mul_assoc _ (_ ^ i),
      ←pow_add,Nat.add_sub_of_le (Finset.mem_range.mp hi).le]
  rw [Finset.sum_congr rfl eq]

omit [IsDomain S] [IsFractionRing S E] in
theorem integral_of_sum [Nontrivial S] {n : ℕ} {c : ℕ → S}
    (h : x ^ n = ∑ i ∈ Finset.range n, algebraMap S E (c i) * x^i) :
    IsIntegral S x := by
  let Q : Polynomial S :=
    Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (-c i) * Polynomial.X ^ i
  refine ⟨Q,?_,?_⟩
  · apply (monic_X_pow n).add_of_left
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi =>
      (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  · change aeval x Q = 0
    simp only [Q,map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C,map_neg,neg_mul,
      Finset.sum_neg_distrib,h,add_neg_cancel]

theorem equation_iff (hb : b ≠ 0) (he : x * algebraMap S E b = algebraMap S E a) :
    Equation a b ↔ IsIntegral S x := by
  constructor
  · rintro ⟨n,c,h⟩
    exact integral_of_sum ((clear hb he).mp h)
  rintro ⟨p,hp,h⟩
  change aeval x p = 0 at h
  rw [aeval_eq_sum_range,Finset.sum_range_succ,hp.coeff_natDegree,one_smul] at h
  refine ⟨p.natDegree,fun i => -p.coeff i,(clear hb he).mpr ?_⟩
  rw [eq_neg_of_add_eq_zero_right h]
  simp only [map_neg,neg_mul,Finset.sum_neg_distrib,Algebra.smul_def]

end
end PhaseTwo.ManuscriptEmbedding.Model
