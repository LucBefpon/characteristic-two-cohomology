import CharTwo.LocalRootSpaceRank

/-!
# The exact adjoint rank for a short root

The entire flat subspace surjects onto the residue with a one
dimensional kernel. Counting the full and perpendicular weight spaces
gives the rank in terms of the number of perpendicular positive roots.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A I : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups} {a : F.P}

namespace DominantRoot
variable (g : d.DominantRoot a) (h : p.RootSpaces)
include g

theorem toral_rank (p : d.RootGroups) (hh : d.HasHigher a) :
    Module.finrank K (F.toralKernel a) + 1 = F.rank := by
  let := G.finite_lie
  let U := subgroupLie F.T.τ.range
  let f := (F.T.dChar a).domRestrict U
  have he : Function.Surjective f := by
    obtain ⟨b,hb,hn,hp⟩ := hh
    intro c
    refine ⟨c • ⟨(p.root _ hb).corootTangent,Root.coroot_mem _⟩,?_⟩
    change F.T.dChar a (c • (p.root _ hb).corootTangent) = c
    rw [map_smul,Root.coroot_pair,g.reciprocal hb hn hp,Int.cast_one,smul_eq_mul,mul_one]
  have hk : f.ker.map U.subtype = F.toralKernel a := by
    rw [show f = _ from rfl,LinearMap.ker_domRestrict,Submodule.map_comap_subtype]
    rfl
  have hu : Module.finrank K U = F.rank := F.T.lie_rank
  have hf := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr he,finrank_top,Module.finrank_self,hu,
    ← U.finrank_map_subtype_eq f.ker,hk,add_comm] at hf
  exact hf

omit [Algebra.FiniteType K A] in
theorem coroot_flat (r : d.Root a) : r.corootTangent ∈ d.flatSpace a := by
  refine Submodule.mem_sup_left ⟨r.coroot_mem,LinearMap.mem_ker.mpr ?_⟩
  rw [r.coroot_pair,g.two,Int.cast_ofNat,CharTwo.two_eq_zero]

include h

theorem shifted_range :
    ((g.shifted h).comp (d.flatSpace a).subtype).range ≤ (p.operatorAt g.root).kernel := by
  rintro _ ⟨v,rfl⟩
  exact g.shifted_flat h v.property

end DominantRoot

namespace CorootBasis
variable (B : d.CorootBasis I) [Fintype I] (g : d.DominantRoot a)
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
include B g h ht

local notation "T" => p.operatorAt g.root

theorem residue_rank (hh : d.HasHigher a) :
    Module.finrank K (T).Residue + 1 = Module.finrank K (d.flatSpace a) := by
  let := G.finite_lie
  let U := d.flatSpace a
  let v := (g.shifted h).comp U.subtype
  let u := (T).represent v (g.shifted_range h)
  have hs : Function.Surjective u := (T).represent_onto _ _ (by
    rw [B.short_centralizer g h ht hh,show v = _ from rfl,
      LinearMap.range_comp,Submodule.range_subtype]
    exact sup_le_sup_left (Submodule.map_mono (B.levi_flat p a)) _)
  let z : U := ⟨(p.root _ g.root).corootTangent,g.coroot_flat _⟩
  have hn : z ≠ 0 := fun e => B.dominant_nonzero g _ (congrArg Subtype.val e)
  have hk : u.ker = K ∙ z := by
    ext w
    rw [LinearMap.mem_ker,show u = _ from rfl,Operator.represent_zero]
    refine (g.shifted_image_iff h w.property).trans ?_
    rw [Submodule.mem_span_singleton,Submodule.mem_span_singleton]
    exact ⟨fun ⟨c,hc⟩ => ⟨c,Subtype.ext hc⟩,fun ⟨c,hc⟩ => ⟨c,congrArg Subtype.val hc⟩⟩
  have he := u.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hs,finrank_top,hk,finrank_span_singleton hn] at he

theorem rank_short (hh : d.HasHigher a) :
    Module.finrank K (T).image + (d.perp d.roots a).card = d.N + 1 := by
  let := G.finite_lie
  have hc := (T).count
  have hr := B.residue_rank g h ht hh
  rw [h.flat_rank] at hr
  have hu := g.toral_rank p hh
  rw [(h.rank ht).dimension] at hc
  omega

end CorootBasis
end
end CharTwo.AffineGroup.Flag.Data
