import PhaseTwo.ManuscriptProductOpposite
import CharTwo.RankMinor

/-!
# A trace identity for the diagonal in all root data

On the upper group the kernel is z(g) z(g⁻¹u). In the second variable
it visibly belongs to the section space. The reversal lemma supplies
membership in the first variable. Use evaluations spanning the dual
to expand in a basis in the second variable.
-/
namespace PhaseTwo.ManuscriptProduct
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular MvPolynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {q : d.SectionData} {a b : F.P} {x y z : A}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem upper_ext (q : d.SectionData) (hx : x ∈ d.inducedSpace a)
    (hy : y ∈ d.inducedSpace a) (he : ∀ u ∈ F.U, u.eval x = u.eval y) : x = y := by
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨u,hu,h⟩ := inducedSpace_nonzero q.big (Submodule.sub_mem _ hx hy) hn
  apply h
  rw [G.regular_apply,map_sub,he u hu,sub_self]

theorem column (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing)
    (hy : y ∈ d.inducedSpace d.rootSum) (hw : y ∈ d.weights.eig G.regularL (-d.rootSum))
    (hz : z ∈ d.inducedSpace d.rootSum) (hs : z^2 = q.highestRho h * y)
    (l : Module.Dual K (d.inducedSpace d.rootSum)) :
    ∃ s ∈ d.inducedSpace d.rootSum, ∀ g ∈ F.U, g.eval s =
      g.eval z * l ⟨G.regularL g z,d.inducedSpace_stable _ _ _ hz⟩ := by
  let D := d.inducedSpace d.rootSum
  let : Module.Finite K D := inducedSpace_finite q.big (q.parameters.contracts q.positive)
    q.representative (q.opposes.reverses q.representative) _
  let e (u : F.U) : Module.Dual K D := u.val.eval.toLinearMap.comp D.subtype
  have he : Submodule.span K (Set.range e) = ⊤ := by
    apply Rank.span_evaluations
    intro v hv
    exact Subtype.ext (upper_ext q v.property (Submodule.zero_mem _) fun u hu =>
      (hv ⟨u,hu⟩).trans (map_zero u.eval).symm)
  have hl : l ∈ Submodule.span K (Set.range e) := by rw [he]; trivial
  induction hl using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨u,rfl⟩ := hm
    exact upper_product red h hr hc hy hw hs u.property
  | zero => exact ⟨0,Submodule.zero_mem _,fun g _ => by rw [map_zero,LinearMap.zero_apply,mul_zero]⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨s,h₁,hs⟩ := h₁
    obtain ⟨t,h₂,ht⟩ := h₂
    exact ⟨s+t,Submodule.add_mem _ h₁ h₂,fun g hg => by
      rw [map_add,hs g hg,ht g hg,LinearMap.add_apply,mul_add]⟩
  | smul c _ _ h₁ =>
    obtain ⟨s,h₁,hs⟩ := h₁
    exact ⟨c • s,Submodule.smul_mem _ c h₁,fun g hg => by
      rw [map_smul,hs g hg,LinearMap.smul_apply,mul_smul_comm]⟩

theorem diagonal (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing)
    (hy : y ∈ d.inducedSpace d.rootSum) (hw : y ∈ d.weights.eig G.regularL (-d.rootSum))
    (hz : z ∈ d.inducedSpace d.rootSum) (hs : z^2 = q.highestRho h * y) :
    ∃ (m : ℕ) (s t : Fin m → A),
      (∀ i, s i ∈ d.inducedSpace d.rootSum) ∧ (∀ i, t i ∈ d.inducedSpace d.rootSum) ∧
      ∀ g ∈ F.U, g.eval z • G.regularL g z = ∑ i, g.eval (s i) • t i := by
  let D := d.inducedSpace d.rootSum
  let : Module.Finite K D := inducedSpace_finite q.big (q.parameters.contracts q.positive)
    q.representative (q.opposes.reverses q.representative) _
  let B := Module.finBasis K D
  choose s hs₁ hs₂ using fun i => column red h hr hc hy hw hz hs (B.coord i)
  refine ⟨_,s,fun i => (B i).val,hs₁,fun i => (B i).property,fun g hg => ?_⟩
  let v : D := ⟨_,d.inducedSpace_stable _ g _ hz⟩
  have he := congrArg D.subtype (B.sum_repr v)
  rw [map_sum] at he
  change g.eval z • D.subtype v = _
  rw [← he,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_smul,hs₂ i g hg]; rfl

end
end PhaseTwo.ManuscriptProduct
