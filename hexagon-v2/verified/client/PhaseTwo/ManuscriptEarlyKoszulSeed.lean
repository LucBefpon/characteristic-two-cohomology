import PhaseTwo.ManuscriptEarlyKoszulSeries

/-! # The translating kernel for the first Frobenius -/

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


/-- The extremal square and Cartier operator supplied by the flag calculation. -/
structure Seed (d : F.Data) where
  red : G.Reductive
  q : d.SectionData
  h : q.parameters.RootSpaces
  nd : d.NoDouble
  central : F.T.SelfCentralizing
  z : A
  y : A
  zmem : z ∈ d.inducedSpace d.rootSum
  traced : q.parameters.traceOp z = 1
  wt : z ∈ d.weights.eig G.regularL 0
  ymem : y ∈ d.inducedSpace d.rootSum
  low : y ∈ d.weights.eig G.regularL (-d.rootSum)
  sq : z^2 = q.highestRho h * y

theorem seed_exists (red : G.Reductive) (d : F.Data) : Nonempty (Seed d) := by
  let := red.domain
  let := G.coordinate_char
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let q := rank.sectionData hr red
  have h : q.parameters.RootSpaces := rank.spaces hr
  obtain ⟨z,hz,ht,hw,y,hy,hl,hs⟩ :=
    LeviCheck.Canonical.exists_extremal_square red d q h hr rank.central
  exact ⟨⟨red,q,h,hr,rank.central,z,y,hz,ht,hw,hy,hl,hs⟩⟩

namespace Seed

variable (s : Seed d)

abbrev top := s.q.highestRho s.h
abbrev trace := s.q.parameters.traceOp

omit [Algebra.FiniteType K A] in
theorem top_mem : s.top ∈ d.inducedSpace d.rootSum := s.q.highestRho_mem s.h

omit [Algebra.FiniteType K A] in
theorem top_at {u : G.Point K} (hu : u ∈ F.U) : u.eval s.top = 1 :=
  s.q.topSection_at_upper (s.q.rhoIndex s.h) hu

omit [Algebra.FiniteType K A] in
theorem top_ne : s.top ≠ 0 := by
  intro h
  have he := s.top_at (unipotents_one _)
  rw [h,map_zero] at he
  exact zero_ne_one he

theorem kernel_symm {u v : G.Point K} (hu : u ∈ F.U) (hv : v ∈ F.U) :
    u.eval (G.regularL v s.z) = v.eval (G.regularL u s.z) := by
  rw [← G.regular_apply,← G.regular_apply,G.regular_left,G.regular_left,
    G.regular_apply,G.regular_apply,
    ← upper_reverse s.red s.h s.ymem s.low s.sq (s.h.upper_mul _ (unipotents_inv hv) _ hu),
    mul_inv_rev,inv_inv]

def space : Submodule K A :=
  Submodule.span K (Set.range (fun g : F.U => G.regularL g.val s.z))

omit [Algebra.FiniteType K A] in
theorem translate_mem {g : G.Point K} (hg : g ∈ F.U) : G.regularL g s.z ∈ s.space :=
  Submodule.subset_span ⟨⟨g,hg⟩,rfl⟩

omit [Algebra.FiniteType K A] in
theorem self_mem : s.z ∈ s.space := by
  have h := s.translate_mem (unipotents_one _)
  rwa [map_one,one_apply_eq_self] at h

omit [Algebra.FiniteType K A] in
theorem space_le : s.space ≤ d.inducedSpace d.rootSum := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact d.inducedSpace_stable _ _ _ s.zmem

theorem finite : Module.Finite K s.space := by
  let := finite_spaces s.q d.rootSum
  exact Module.Finite.of_injective (Submodule.inclusion s.space_le)
    (Submodule.inclusion_injective _)

end Seed

end
end PhaseTwo.Manuscript.Koszul
