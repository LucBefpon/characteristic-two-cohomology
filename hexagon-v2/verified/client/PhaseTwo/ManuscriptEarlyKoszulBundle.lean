import PhaseTwo.ManuscriptEarlyKoszulEntryMul

/-! # The matrix identity after two Frobenius steps -/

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

def bundle (i : J × J) := H.v i.1 * s.block (H.hv i.2) (H.hv i.2)

theorem bundle_mem (i : J × J) : H.bundle i ∈ d.inducedSpace (d.rootSum+d.rootSum) :=
  inducedSpace_mul (s.space_le (H.hv _)) (s.block_mem (H.hv _) (H.hv _))

theorem bundle_top (i : J × J) : s.top * H.bundle i = H.v i.1 * H.v i.2 ^ 2 := by
  rw [bundle,mul_left_comm,s.block_mul,pow_two]

theorem bundle_expand (hx : x ∈ d.inducedSpace (four μ)) (j : J × J) :
    H.bundle j*x = ∑ i, H.result x i j ^ 4 * H.bundle i := by
  let := s.red.domain
  apply mul_left_cancel₀ s.top_ne
  rw [← mul_assoc,H.bundle_top,mul_right_comm,H.expand hx,Finset.sum_mul,
    Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc,← mul_pow,mul_comm (H.entry x k j.1),
    H.expand (H.entry_mem hx k j.1),sum_squares K,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_left_comm s.top,H.bundle_top,result]
  dsimp only
  ring

theorem bundle_z : ∃ i, s.top * H.bundle i = s.z^2*s.z := by
  obtain ⟨i,hi⟩ := H.distinguished
  exact ⟨(i,i),by rw [H.bundle_top];simp only [hi,mul_comm]⟩

end Frame

end
end PhaseTwo.Manuscript.Koszul
