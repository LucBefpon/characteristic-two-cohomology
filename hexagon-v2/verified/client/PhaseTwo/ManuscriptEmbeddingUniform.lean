import PhaseTwo.ManuscriptEmbeddingBoundary

/-!
# A common power of the splitting works on an affine chart
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [IsDomain R] [Algebra R E] [IsFractionRing R E]

theorem common_multiple {ι : Type} [Fintype ι] (r : ι → E) (hr : ∀ i, r i ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∀ i, ∃ b : R, algebraMap R E c / r i = algebraMap R E b := by
  choose a b hb he using fun i => Jacobson.clear_square R (r i)
  have hn (i : ι) : a i ≠ 0 := by
    intro h
    have h₀ := he i
    rw [h,map_zero] at h₀
    exact mul_ne_zero (hr i) (Jacobson.denominator_ne_zero E (hb i)) h₀
  refine ⟨∏ i, a i,Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),fun i => ?_⟩
  obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  refine ⟨b i ^2*d,?_⟩
  rw [hd,map_mul,←he,map_mul,mul_assoc,mul_div_cancel_left₀ _ (hr i)]

variable [CharP K 2] [IsAlgClosed K] [CharP R 2] [IsScalarTower K R E]
    {T : Subalgebra K E} [Algebra.FiniteType K T] [IsFractionRing T E] [IsIntegrallyClosed T]
    {D U : E →+ E} {V : R →+ R} {u : ℕ}

theorem Compatible.uniform (h : Compatible F X C D) (hb : Boundary X T)
    (hu : FLinear u U) (hv : ∀ a, U (algebraMap R E a) = algebraMap R E (V a)) (b : R) :
    ∃ n : ℕ, ∀ e ≥ n, ∀ z ∈ T, iter D e (U (algebraMap R E b*z)) ∈ T := by
  let := Algebra.FiniteType.isNoetherianRing K T
  let := charP_of_injective_algebraMap (algebraMap K T).injective 2
  obtain ⟨m,s,hs⟩ := spanning K T u
  choose n hn using fun i => h.value hb hu hv b (s i)
  refine ⟨Finset.univ.sup n,fun e he z hz => ?_⟩
  obtain ⟨a,ha⟩ := hs (⟨z,hz⟩ : T)
  have he' : z = ∑ i, (a i : E)^(2^u)*(s i : E) := by
    change algebraMap T E (⟨z,hz⟩ : T) = _
    rw [←ha,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_pow];rfl
  rw [he',Finset.mul_sum,map_sum,map_sum]
  refine T.sum_mem fun i hi => ?_
  rw [mul_left_comm,hu]
  exact hn i e ((Finset.le_sup (f := n) hi).trans he) _ (a i).property

end
end PhaseTwo.ManuscriptEmbedding
