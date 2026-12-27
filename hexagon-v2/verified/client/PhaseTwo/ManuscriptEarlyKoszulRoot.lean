import PhaseTwo.ManuscriptEarlyKoszulBlock

/-! # Cartier contraction in one step -/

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


namespace Seed
variable (s : Seed d)

def root (x : A) : A := Function.invFun (fun t : A => t^2) (s.trace x)

theorem sq_inj (s : Seed d) {x y : A} (he : x^2 = y^2) : x = y := by
  let := s.red.domain
  let := G.coordinate_char
  exact frobenius_inj A 2 he

theorem root_spec (hx : x ∈ d.inducedSpace (d.rootSum+(μ+μ))) :
    s.root x ∈ d.inducedSpace μ ∧ (s.root x)^2 = s.trace x := by
  obtain ⟨v,hv,he⟩ := s.h.trace_root s.central s.q.separates s.red.smooth hx
  have h : s.root x = v := by
    unfold root trace
    rw [← he]
    exact Function.leftInverse_invFun (fun _ _ h => s.sq_inj h) v
  rw [h]
  exact ⟨hv,he⟩

theorem root_zero : s.root 0 = 0 := by
  have hh := (s.root_spec (μ := 0) (Submodule.zero_mem _)).2
  apply s.sq_inj
  rw [hh,map_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem root_add (hx : x ∈ d.inducedSpace (d.rootSum+(μ+μ)))
    (hy : y ∈ d.inducedSpace (d.rootSum+(μ+μ))) :
    s.root (x+y) = s.root x + s.root y := by
  apply s.sq_inj
  rw [(s.root_spec (Submodule.add_mem _ hx hy)).2,map_add,AffineGroup.add_sq K,
    (s.root_spec hx).2,(s.root_spec hy).2]

omit [Algebra.FiniteType K A] in
theorem semi (x y : A) : s.trace (x^2*y) = x^2*s.trace y := s.q.parameters.trace_semi _ _

end Seed

end
end PhaseTwo.Manuscript.Koszul
