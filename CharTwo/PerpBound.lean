import CharTwo.PerpResidual
import CharTwo.LocalFlatPlacement

/-! # The residual estimate in all three cases of the central lattice -/
namespace CharTwo.AffineGroup.Flag.Data.DominantRoot
open CharTwo.Lattice CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {a b : F.P} {p : d.RootGroups} {x : G.lie} (g : d.DominantRoot a)
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
local notation "T" => p.operatorAt g.root
local notation "r" => p.root a g.root
variable {W J : Type} [AddCommGroup W] [Module K W] [Fintype J]
    {P : Law K W J} (f : G.SubspaceModel P (d.flatSpace a)) (s : G.Smooth)
local notation "R" => G.residualLaw (p.vectors a) (p.vectors_square g.root) s

theorem toral_lower (F : G.Flag) (a : F.P) :
    F.rank ≤ Module.finrank K (F.toralKernel a) + 1 := by
  let := G.finite_lie
  let U := subgroupLie F.T.τ.range
  let t := (F.T.dChar a).domRestrict U
  have hk : t.ker.map U.subtype = F.toralKernel a := by
    rw [show t = _ from rfl,LinearMap.ker_domRestrict,Submodule.map_comap_subtype]
    rfl
  have hu : Module.finrank K U = F.rank := F.T.lie_rank
  have he := t.finrank_range_add_finrank_ker
  rw [hu,← U.finrank_map_subtype_eq t.ker,hk] at he
  have hb := Submodule.finrank_le t.range
  rw [Module.finrank_self] at hb
  omega

omit [Algebra.FiniteType K A] in
theorem even_dim {b : F.P} (he : a = b+b) : Module.finrank K (F.toralKernel a) = F.rank := by
  have hh : F.toralKernel a = subgroupLie F.T.τ.range :=
    le_antisymm inf_le_left (fun _ hx => ⟨hx,LinearMap.mem_ker.mpr (even_vanish he hx)⟩)
  rw [hh,F.T.lie_rank]

include g h ht f

theorem residual_bound (hr : d.cascade.card = d.r) (ih : P.Domain (d.lowerD a)) :
    ResidualBound s (p.vectors a) (p.vectors_square g.root) d.D := by
  let := G.finite_lie
  have hh := (T).count
  rw [(h.rank ht).dimension] at hh
  obtain ⟨b,hb,_⟩ := highest_in_cascade d.recursion ⟨a,g.root⟩
  have h₀ := Finset.card_pos.mpr (show d.cascade.Nonempty from ⟨b,hb⟩)
  rcases g.dichotomy with ⟨c,he⟩|⟨v,hv⟩
  · obtain ⟨hd,hl,_⟩ := g.line_residual h f s (g.even_line h ht he) ih
    rw [h.flat_rank,even_dim he] at hl
    apply ResidualBound.of_domain hd
    change Module.finrank K (T).image + _ ≤ _
    rw [D,Flag.Data.lowerD]
    omega
  have ht' := toral_lower F a
  by_cases he : (r).corootTangent = 0
  · obtain ⟨hd,_,hl⟩ := g.line_residual h f s (g.absent_line h ht hv he) ih
    have hu := hl he
    rw [h.flat_rank] at hu
    apply ResidualBound.of_domain hd
    change Module.finrank K (T).image + _ ≤ _
    rw [D,Flag.Data.lowerD]
    omega
  obtain ⟨hd,hl⟩ := g.plain_residual h f s hv he ht ih
  rw [h.flat_rank] at hl
  apply ResidualBound.of_domain hd
  change Module.finrank K (T).image + _ ≤ _
  rw [D,Flag.Data.lowerD]
  omega

section
attribute [local instance] FlatPlacement.ring FlatPlacement.algebra FlatPlacement.finite

variable [IsAlgClosed K] [IsDomain A]

omit f in
theorem bound_of_placement (hr : d.cascade.card = d.r) (L : d.FlatPlacement a)
    (ih : L.H.TheoremAAt L.red.smooth ∧ L.e.TheoremBAt L.red.smooth) :
    ResidualBound s (p.vectors a) (p.vectors_square g.root) d.D := by
  apply g.residual_bound h ht (L.incl.closed_model L.closed L.space) s hr
  rw [L.dimension g h ht]
  exact domain_of_joint ih

end

end
end CharTwo.AffineGroup.Flag.Data.DominantRoot
