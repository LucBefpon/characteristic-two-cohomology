import PhaseTwo.ManuscriptEarlyKoszulSeed

/-! # A finite expansion of the reproducing kernel -/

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

theorem dual (l : Module.Dual K s.space) :
    ∃ x ∈ s.space, ∀ (u : G.Point K) (hu : u ∈ F.U), u.eval x = l ⟨G.regularL u s.z,s.translate_mem hu⟩ := by
  let := s.finite
  let e (v : F.U) : Module.Dual K s.space := v.val.eval.toLinearMap.comp s.space.subtype
  have he : Submodule.span K (Set.range e) = ⊤ := by
    apply Rank.span_evaluations
    intro v hv
    exact Subtype.ext (upper_ext s.q (s.space_le v.property) (Submodule.zero_mem _) fun u hu =>
      (hv ⟨u,hu⟩).trans (map_zero u.eval).symm)
  have hl : l ∈ Submodule.span K (Set.range e) := by rw [he]; trivial
  induction hl using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨v,rfl⟩ := hm
    exact ⟨_,s.translate_mem v.property,fun _ hu => s.kernel_symm hu v.property⟩
  | zero => exact ⟨0,Submodule.zero_mem _,fun g _ => map_zero g.eval⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨x,hx,he⟩ := h₁
    obtain ⟨y,hy,hf⟩ := h₂
    exact ⟨x+y,Submodule.add_mem _ hx hy,fun g hg => by
      rw [map_add,he g hg,hf g hg,LinearMap.add_apply]⟩
  | smul c _ _ h₁ =>
    obtain ⟨x,hx,he⟩ := h₁
    exact ⟨c • x,Submodule.smul_mem _ c hx,fun g hg => by
      rw [map_smul,he g hg,LinearMap.smul_apply]⟩

end Seed

structure Frame (s : Seed d) (J : Type) [Fintype J] where
  v : J → A
  w : J → A
  hv (i) : v i ∈ s.space
  hw (i) : w i ∈ s.space
  distinguished : ∃ i, v i = s.z
  diagonal : ∀ g ∈ F.U, G.regularL g s.z = ∑ i, g.eval (v i) • w i

theorem Seed.frame (s : Seed d) : ∃ n, Nonempty (Frame s (Option (Fin n))) := by
  let := s.finite
  let B := Module.finBasis K s.space
  choose t ht ht' using fun i => s.dual (B.coord i)
  let v := fun j => Option.elim j s.z t
  let w := fun j => Option.elim j 0 (fun i => (B i).val)
  have hv (i) : v i ∈ s.space := by
    cases i
    · exact s.self_mem
    · exact ht _
  have hw (i) : w i ∈ s.space := by
    cases i
    · exact Submodule.zero_mem _
    · exact (B _).property
  refine ⟨_,⟨⟨v,w,hv,hw,⟨none,rfl⟩,?_⟩⟩⟩
  intro g hg
  let x : s.space := ⟨_,s.translate_mem hg⟩
  have he := congrArg s.space.subtype (B.sum_repr x)
  rw [map_sum] at he
  rw [Fintype.sum_option,show w none = 0 from rfl,smul_zero,zero_add]
  refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  change _ = g.eval (t i) • (B i).val
  rw [map_smul,ht' i g hg]
  rfl

end
end PhaseTwo.Manuscript.Koszul
