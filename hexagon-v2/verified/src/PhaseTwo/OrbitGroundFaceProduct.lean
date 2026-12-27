import PhaseTwo.OrbitGroundFaceSelect

/-! # The orbit projector for an additive set of surviving weights is multiplicative -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
variable [FiniteDimensional K E] [IsGalois K E]
open scoped Classical
namespace Cut
variable (h : Cut s f P)


theorem select_fixed {a : s.Index} (ha : a ∈ active s P) (x : R) :
    s.select (active s P) (s.projection a x) = s.projection a x := by
  have he := LinearMap.congr_fun (s.select_projection (active s P) a) x
  rw [ite_eq_left ha] at he
  exact he

include h in
theorem select_one (ho : ∀ i ∉ P, s.pr i 1 = 0) : s.select (active s P) 1 = 1 := by
  apply GaloisProjection.one_injective E (K := K)
  change (1:E) ⊗ₜ[K] s.select (active s P) 1 = (1:E) ⊗ₜ[K] (1:R)
  apply s.separate
  intro i
  rw [h.read_select]
  split
  · rfl
  next hi => exact (ho i hi).symm

variable [Add I] (hm : s.Multiplicative) (hp : ∀ i ∈ P, ∀ j ∈ P, i+j ∈ P)
include h hm hp

theorem select_product {a b : s.Index} (ha : a ∈ active s P) (hb : b ∈ active s P) (x y : R) :
    s.select (active s P) (s.projection a x * s.projection b y) =
      s.projection a x * s.projection b y := by
  rw [← hm.projection_product a b x y,map_sum]
  refine Finset.sum_congr rfl fun c hc => select_fixed ?_ _
  obtain ⟨i,hi,j,hj,hz⟩ := s.mem_productIndices.mp hc
  exact (h.active_iff hz).mpr (hp i ((h.active_iff hi).mp ha) j ((h.active_iff hj).mp hb))

theorem select_pair (a b : s.Index) (x y : R) :
    s.select (active s P) (s.projection a x * s.projection b y) =
      s.select (active s P) (s.projection a x) * s.select (active s P) (s.projection b y) := by
  by_cases ha : a ∈ active s P
  · rw [select_fixed ha]
    by_cases hb : b ∈ active s P
    · rw [select_fixed hb,h.select_product hm hp ha hb]
    rw [(h.zero_iff _).mp (h.inactive hb y),mul_zero,← h.zero_iff,map_mul,h.inactive hb,mul_zero]
  rw [(h.zero_iff _).mp (h.inactive ha x),zero_mul,← h.zero_iff,map_mul,h.inactive ha,zero_mul]

theorem select_mul (x y : R) :
    s.select (active s P) (x*y) = s.select (active s P) x * s.select (active s P) y := by
  have total (z : R) := s.projection_total z (t := (s.projection_finite z).toFinset)
    (fun _ hz => (Set.Finite.mem_toFinset _).mpr hz)
  conv_lhs => rw [← total x,← total y]
  conv_rhs => rw [← total x,← total y]
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum,h.select_pair hm hp]

end Cut

end
end PhaseTwo.OrbitGroundFace
