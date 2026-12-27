import PhaseTwo.ManuscriptEmbeddingChartMotion

/-!
# The two factors of the moving rank-one matrix stay inside the degree bound
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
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

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

open Polynomial
variable {γ : K → G.Point K}

variable {L M N : Submodule K E} {T : Subalgebra K E} {b : E}

variable {u r : M → Polynomial E} {d₀ : Polynomial E}

variable [Infinite K]

theorem Along.dual (h : Along X γ M b u r d₀) (hl : Envelope X L) (hp : Pair T L M N b)
    {y : E} (hy : y ∈ N) :
    ∃ q : Polynomial E, q.coeff 0 = y ∧ ∀ x : M, Moves X γ ((x : E)*y) (u x*q) := by
  obtain ⟨v,hv⟩ := h.move.regular y (hl.ordinary_mem (by
    simpa only [one_mul] using hp.products 1 hp.one y hy))
  let o := unitIndex M h.one
  have hi (x : M) : r o ∣ r x*v := by
    obtain ⟨w,hw⟩ := h.move.regular _ (hl.ordinary_mem (hp.products x x.property y hy))
    refine ⟨w,ext_poly (K := K) fun t => ?_⟩
    rw [eval_mul,eval_mul,h.family x t,h.family o t,hv,hw]
    simp only [o,unitIndex,one_mul,map_mul]
    ring
  obtain ⟨q,hq⟩ := h.column.reduce o hi
  have ho : (u o).eval 0 = 1 := h.origin o
  refine ⟨q,?_,fun x t => ?_⟩
  · have he := h.move.zero (x := y) hv
    rwa [hq,eval_mul,ho,one_mul,←coeff_zero_eq_eval_zero] at he
  rw [eval_mul,h.ratio,map_mul, mul_comm _ (translate X E (γ t) x),mul_assoc]
  rw [← hv t,hq,eval_mul]

theorem Along.in_bound (h : Along X γ M b u r d₀) (hl : Envelope X L) (hp : Pair T L M N b)
    (x : M) (i : ℕ) (y : E) (hy : y ∈ N) : (u x).coeff i * y ∈ L := by
  obtain ⟨q,hq,hv⟩ := h.dual hl hp hy
  have ht (t : K) : (u x*q).eval (algebraMap K E t) ∈ L := by
    rw [hv x t]; exact hl.stable _ _ (hp.products x x.property y hy)
  exact hq ▸ hl.products _ _ (coeff_in ht) i 0

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
