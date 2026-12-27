import PhaseTwo.ManuscriptEmbeddingChartBoundary

/-!
# The primitive denominator is regular at each prime divisor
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

variable {V : Subalgebra K E}

def Clears (V : Subalgebra K E) (a z : Polynomial E) : Prop :=
  ∃ p : Polynomial V, p.eval 0 = 1 ∧ a ∣ z * p.map (algebraMap V E)

theorem clears_span {a z : Polynomial E} (h : z ∈ Ideal.span (Set.range r))
    (hs : ∀ x, Clears V a (r x)) : Clears V a z := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨x,rfl⟩ := h;exact hs x
  | zero => exact ⟨1,eval_one,by rw [zero_mul];exact dvd_zero _⟩
  | add p q _ _ hp hq =>
    obtain ⟨v,hv,hd⟩ := hp
    obtain ⟨w,hw,he⟩ := hq
    refine ⟨v*w,by rw [eval_mul,hv,hw,one_mul],?_⟩
    rw [Polynomial.map_mul,add_mul,←mul_assoc,←mul_assoc,mul_right_comm q]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left he _)
  | smul c p _ hp =>
    obtain ⟨q,hq,hd⟩ := hp
    exact ⟨q,hq,by rw [smul_eq_mul,mul_assoc];exact dvd_mul_of_dvd_right hd c⟩

variable [Infinite K]

theorem Along.regular_base [IsFractionRing V E] [IsIntegrallyClosed V]
    (h : Along X γ M b u r d₀) (hv : ∀ x : M, AtOrigin X γ V (x : E)) :
    ∃ p : Polynomial V, p.map (algebraMap V E) = u (unitIndex M h.one) := by
  let o := unitIndex M h.one
  have hd : ∀ x, Clears V (r o) (r x) := by
    intro x
    obtain ⟨d,n,h₀,he⟩ := hv x
    refine ⟨d,h₀,n.map (algebraMap V E),ext_poly (K := K) fun t => ?_⟩
    rw [eval_mul,eval_mul,h.family o t,h.family x t,← he]
    simp only [o,unitIndex,one_mul,map_mul]
    ring
  obtain ⟨p,hp,hp'⟩ := clears_span h.column.minimal hd
  rw [h.column.divides,mul_comm (u o)] at hp'
  exact ManuscriptPicard.normalized_factor hp (h.origin o)
    ((mul_dvd_mul_iff_left h.column.nz).mp hp')

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
