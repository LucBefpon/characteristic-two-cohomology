import PhaseTwo.ManuscriptEarlyKoszulSeed

/-! # Products in the space of translates divide by the highest section -/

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

theorem product {u v : G.Point K} (hu : u ∈ F.U) (hv : v ∈ F.U) :
    ∃ t ∈ d.inducedSpace d.rootSum,
      G.regularL u s.z * G.regularL v s.z = s.top * t := by
  have hv' := s.h.upper_mul _ (unipotents_inv hu) _ hv
  obtain ⟨t,ht,he⟩ := upper_product s.red s.h s.nd s.central s.ymem s.low s.sq hv'
  have h₁ := s.space_le (s.translate_mem hu)
  have h₂ := s.space_le (s.translate_mem hv)
  have hh := d.inducedSpace_stable _ u _ ht
  refine ⟨_,hh,upper_ext s.q (inducedSpace_mul h₁ h₂) (inducedSpace_mul s.top_mem hh) ?_⟩
  intro g hg
  have hg' := s.h.upper_mul _ (unipotents_inv hu) _ hg
  rw [map_mul,map_mul,s.top_at hg,one_mul,← G.regular_apply (G.regularL u t),
    G.regular_left,G.regular_apply,he _ hg',s.kernel_symm hv' hg']
  simp only [← G.regular_apply,G.regular_left,mul_inv_rev,inv_inv]
  rw [show v⁻¹*u*(u⁻¹*g) = v⁻¹*g by group]

def sub : Submodule K A := (d.inducedSpace d.rootSum).map (LinearMap.mul K A s.top)

theorem divide (hx : x ∈ s.space) (hy : y ∈ s.space) : x*y ∈ s.sub := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul];exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul];exact Submodule.add_mem _ ha hb
  | smul c _ _ hu => rw [smul_mul_assoc];exact Submodule.smul_mem _ _ hu
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add];exact Submodule.add_mem _ ha hb
    | smul c _ _ hv => rw [mul_smul_comm];exact Submodule.smul_mem _ _ hv
    | mem _ h =>
      obtain ⟨v,rfl⟩ := h
      obtain ⟨t,ht,he⟩ := s.product u.property v.property
      exact ⟨t,ht,he.symm⟩

theorem block_exists (hx : x ∈ s.space) (hy : y ∈ s.space) :
    ∃ t ∈ d.inducedSpace d.rootSum, s.top*t = x*y := s.divide hx hy

def block (hx : x ∈ s.space) (hy : y ∈ s.space) := (s.block_exists hx hy).choose

theorem block_mem (hx : x ∈ s.space) (hy : y ∈ s.space) :
    s.block hx hy ∈ d.inducedSpace d.rootSum := (s.block_exists hx hy).choose_spec.1

theorem block_mul (hx : x ∈ s.space) (hy : y ∈ s.space) :
    s.top * s.block hx hy = x*y := (s.block_exists hx hy).choose_spec.2

end Seed

end
end PhaseTwo.Manuscript.Koszul
