import PhaseTwo.ManuscriptEarlyKoszulEntries

/-! # Multiplicativity of the first Cartier matrix -/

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

theorem pair_expand (hy : y ∈ d.inducedSpace (ν+ν)) (i j : J) :
    H.pair i j*y = ∑ k, H.entry y k j ^ 2 * H.pair i k := by
  let := s.red.domain
  apply mul_left_cancel₀ s.top_ne
  rw [← mul_assoc,H.pair_mul,mul_assoc,H.expand hy,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm s.top,H.pair_mul]
  ring

theorem entry_mul (hx : x ∈ d.inducedSpace (μ+μ)) (hy : y ∈ d.inducedSpace (ν+ν)) (i j : J) :
    H.entry (x*y) i j = ∑ k, H.entry x i k * H.entry y k j := by
  have hxy := inducedSpace_mul hx hy
  rw [show μ+μ+(ν+ν) = (μ+ν)+(μ+ν) by abel] at hxy
  apply s.sq_inj
  rw [H.entry_sq hxy,mul_comm x y,← mul_assoc,H.pair_expand hy,
    Finset.sum_mul,map_sum,sum_squares K]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc,s.semi,mul_pow,H.entry_sq hx,mul_comm]

theorem entry_sum {L : Type} (r : Finset L) (u : L → A)
    (hu : ∀ l ∈ r, u l ∈ d.inducedSpace (μ+μ)) (i j : J) :
    H.entry (∑ l ∈ r, u l) i j = ∑ l ∈ r, H.entry (u l) i j := by
  apply s.sq_inj
  rw [H.entry_sq (Submodule.sum_mem _ hu),Finset.mul_sum,map_sum,sum_squares K]
  exact Finset.sum_congr rfl fun l hl => (H.entry_sq (hu l hl) i j).symm

def result (x : A) (i j : J × J) := H.entry (H.entry x i.1 j.1) i.2 j.2

abbrev twice (μ : F.P) := μ+μ
abbrev four (μ : F.P) := twice (twice μ)

theorem result_mem (hx : x ∈ d.inducedSpace (four μ)) (i j : J × J) :
    H.result x i j ∈ d.inducedSpace μ := H.entry_mem (H.entry_mem hx _ _) _ _

theorem result_zero (i j : J × J) : H.result 0 i j = 0 := by
  rw [result,H.entry_zero,H.entry_zero]

theorem result_add (hx : x ∈ d.inducedSpace (four μ)) (hy : y ∈ d.inducedSpace (four μ))
    (i j : J × J) : H.result (x+y) i j = H.result x i j + H.result y i j := by
  unfold result
  rw [H.entry_add hx hy,H.entry_add (H.entry_mem hx _ _) (H.entry_mem hy _ _)]

theorem result_mul (hx : x ∈ d.inducedSpace (four μ)) (hy : y ∈ d.inducedSpace (four ν))
    (i j : J × J) :
    H.result (x*y) i j = ∑ k, H.result x i k * H.result y k j := by
  unfold result
  rw [H.entry_mul hx hy,Fintype.sum_prod_type]
  have hm (k : J) : H.entry x i.1 k * H.entry y k j.1 ∈ d.inducedSpace ((μ+ν)+(μ+ν)) := by
    rw [show (μ+ν)+(μ+ν) = μ+μ+(ν+ν) by abel]
    exact inducedSpace_mul (H.entry_mem hx _ _) (H.entry_mem hy _ _)
  rw [H.entry_sum _ _ (fun k _ => hm k)]
  exact Finset.sum_congr rfl fun k _ => H.entry_mul (H.entry_mem hx _ _) (H.entry_mem hy _ _) _ _

end Frame

end
end PhaseTwo.Manuscript.Koszul
