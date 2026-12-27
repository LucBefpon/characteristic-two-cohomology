import PhaseTwo.ManuscriptEarlyKoszulFrame
import PhaseTwo.ManuscriptEarlyKoszulRoot

/-! # The first matrix of Cartier coefficients -/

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

def pair (i j : J) := s.block (H.hw i) (H.hv j)

theorem pair_mem (i j : J) : H.pair i j ∈ d.inducedSpace d.rootSum :=
  s.block_mem (H.hw i) (H.hv j)

theorem pair_mul (i j : J) : s.top * H.pair i j = H.w i * H.v j :=
  s.block_mul (H.hw i) (H.hv j)

def entry (x : A) (i j : J) := s.root (H.pair i j * x)

theorem entry_mem (hx : x ∈ d.inducedSpace (μ+μ)) (i j : J) :
    H.entry x i j ∈ d.inducedSpace μ :=
  (s.root_spec (inducedSpace_mul (H.pair_mem i j) hx)).1

theorem entry_sq (hx : x ∈ d.inducedSpace (μ+μ)) (i j : J) :
    H.entry x i j ^ 2 = s.trace (H.pair i j * x) :=
  (s.root_spec (inducedSpace_mul (H.pair_mem i j) hx)).2

theorem entry_zero (i j : J) : H.entry 0 i j = 0 := by
  rw [entry,mul_zero,s.root_zero]

theorem entry_add (hx : x ∈ d.inducedSpace (μ+μ)) (hy : y ∈ d.inducedSpace (μ+μ)) (i j : J) :
    H.entry (x+y) i j = H.entry x i j + H.entry y i j := by
  unfold entry
  rw [mul_add,s.root_add (inducedSpace_mul (H.pair_mem i j) hx)
    (inducedSpace_mul (H.pair_mem i j) hy)]

theorem recover (g : G.Point K) (hg : g ∈ F.U) (x : A) :
    g.eval x = ∑ i, g.eval (H.v i) * g.eval (s.trace (H.w i * x)) := by
  have hh := recover_at s.h s.zmem s.wt s.traced g x
  rw [H.diagonal g hg,Finset.sum_mul,map_sum,map_sum] at hh
  refine hh.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_mul_assoc,map_smul,map_smul,smul_eq_mul]

theorem expand (hx : x ∈ d.inducedSpace (μ+μ)) (j : J) :
    H.v j*x = ∑ i, H.v i * H.entry x i j ^ 2 := by
  apply upper_ext s.q (inducedSpace_mul (s.space_le (H.hv j)) hx)
  · apply Submodule.sum_mem
    intro i _
    rw [pow_two]
    exact inducedSpace_mul (s.space_le (H.hv i))
      (inducedSpace_mul (H.entry_mem hx i j) (H.entry_mem hx i j))
  intro g hg
  have hh := H.recover g hg (s.top*(H.v j*x))
  rw [map_mul,s.top_at hg,one_mul] at hh
  rw [hh,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : H.w i * (s.top*(H.v j*x)) = s.top^2 * (H.pair i j*x) := by
    rw [pow_two,mul_assoc s.top,← mul_assoc s.top (H.pair i j) x,H.pair_mul]
    ring
  rw [he,s.semi,map_mul,map_pow,s.top_at hg,one_pow,one_mul,map_mul g.eval,H.entry_sq hx]

end Frame

end
end PhaseTwo.Manuscript.Koszul
