import PhaseTwo.ManuscriptEarlyKoszulBundle
import PhaseTwo.ManuscriptEarlyKoszulDoubleRoot

/-! # Compatibility of the endpoint with matrix multiplication -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {μ ν : F.P} {x y z : A}


namespace Frame
variable {J : Type} [Fintype J] {s : Seed d} (H : Frame s J)

def endpoint (x : A) (j : J × J) := s.contract (H.bundle j*x)
def nextWeight (d : F.Data) (μ : F.P) := d.rootSum + four μ

theorem bundle_prod (hx : x ∈ d.inducedSpace (nextWeight d μ)) (j : J × J) :
    H.bundle j*x ∈ d.inducedSpace (Seed.twiceStep d μ) := by
  have hh := inducedSpace_mul (H.bundle_mem j) hx
  rw [show d.rootSum+d.rootSum+nextWeight d μ = Seed.twiceStep d μ by
    unfold nextWeight Seed.twiceStep Seed.step four twice;abel] at hh
  exact hh

theorem endpoint_mem (hx : x ∈ d.inducedSpace (nextWeight d μ)) (j : J × J) :
    H.endpoint x j ∈ d.inducedSpace μ := s.contract_mem (H.bundle_prod hx j)

theorem endpoint_zero (j : J × J) : H.endpoint 0 j = 0 := by
  rw [endpoint,mul_zero,s.contract_zero]

theorem endpoint_add (hx : x ∈ d.inducedSpace (nextWeight d μ))
    (hy : y ∈ d.inducedSpace (nextWeight d μ)) (j : J × J) :
    H.endpoint (x+y) j = H.endpoint x j + H.endpoint y j := by
  unfold endpoint
  rw [mul_add,s.contract_add (H.bundle_prod hx _) (H.bundle_prod hy _)]

theorem endpoint_mul (hx : x ∈ d.inducedSpace (four μ))
    (hy : y ∈ d.inducedSpace (nextWeight d ν)) (j : J × J) :
    H.endpoint (x*y) j = ∑ i, H.result x i j * H.endpoint y i := by
  have hm (i : J × J) :
      H.result x i j ^ 4 * H.bundle i * y ∈ d.inducedSpace (Seed.twiceStep d (μ+ν)) := by
    rw [mul_assoc,show Seed.twiceStep d (μ+ν) = four μ + Seed.twiceStep d ν by
      unfold Seed.twiceStep Seed.step four twice;abel]
    exact inducedSpace_mul (Seed.fourth_mem (H.result_mem hx i j)) (H.bundle_prod hy i)
  rw [endpoint,← mul_assoc,H.bundle_expand hx,Finset.sum_mul,
    s.contract_sum _ _ (fun i _ => hm i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_assoc,s.contract_mul (H.bundle_prod hy i) (H.result_mem hx i j)]
    rfl

theorem endpoint_law (hx : x ∈ d.inducedSpace μ) (j : J × J) :
    H.endpoint (s.top*x^4) j = H.endpoint s.top j * x := by
  have ht : s.top ∈ d.inducedSpace (nextWeight d 0) := by
    simp [nextWeight,four,twice,s.top_mem]
  rw [endpoint,mul_comm s.top,mul_left_comm,s.contract_mul (H.bundle_prod ht j) hx,mul_comm]
  rfl

theorem endpoint_distinguished : ∃ j, H.endpoint s.top j = 1 := by
  obtain ⟨i,hi⟩ := H.bundle_z
  exact ⟨i,by rw [endpoint,mul_comm,hi,s.contract_z]⟩

end Frame

end
end PhaseTwo.Manuscript.Koszul
