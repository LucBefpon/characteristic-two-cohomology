import CharTwo.LocalShortKernel

/-!
# Cohomology of the short-root centralizer quotient

The replacement map induces a surjection from the perpendicular
restricted law. Its kernel is either zero or a central toral line,
so its pullback is an algebra isomorphism on cohomology.
-/

namespace CharTwo.AffineGroup.Flag.Data.CorootBasis
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A W I J : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data} [Fintype I]
    [AddCommGroup W] [Module K W] {P : Law K W J}
    {p : d.RootGroups} {a : F.P} (B : d.CorootBasis I) (g : d.DominantRoot a)
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (s : G.Smooth)
    (f : G.SubspaceModel P (B.levi p a))

local notation "T" => p.operatorAt g.root
local notation "R" => G.residualLaw (p.vectors a) (p.vectors_square g.root) s
set_option maxHeartbeats 600000

include g h ht f

theorem short_cohom [Fintype J] (higher : d.HasHigher a) :
    Nonempty ((R).D.H ≃ₐ[K] P.D.H) := by
  let t := (g.shifted h).comp f.incl
  have ht' : t.range = (B.levi p a).map (g.shifted h) := by
    rw [show t = _ from rfl,LinearMap.range_comp,f.space]
  have hu : t.range ≤ (T).kernel := ht'.le.trans (B.shifted_le g h)
  let u := (T).represent t hu
  have hu' : P.Scaled (R) u 1 := residual_scaled s _ hu fun w => by
    change G.rsq (g.shifted h (f.incl w)) - g.shifted h (f.incl (P.sq w)) ∈ (T).image
    rw [← f.square]
    exact g.flat_square h (B.levi_flat p a (f.mem w))
  have hs : Function.Surjective u := (T).represent_onto _ hu (by
    rw [B.short_centralizer g h ht higher,ht'])
  have hk (w : W) : u w = 0 ↔ f.incl w ∈ K ∙ (p.root a g.root).corootTangent := by
    rw [show u w = _ from rfl,Operator.represent_zero]
    exact g.shifted_image_iff h (B.levi_flat p a (f.mem w))
  by_cases hh : (p.root a g.root).corootTangent ∈ B.levi p a
  · obtain ⟨z,hz⟩ := f.obtain_mem hh
    have hz' : P.Toral z := f.toral z (by rw [hz,Root.coroot_square])
      (by rw [hz];exact B.coroot_kernel p _)
    have hn : z ≠ 0 := by
      intro he'
      rw [he',map_zero] at hz
      exact B.dominant_nonzero g _ hz.symm
    have hk' (w : W) : u w = 0 ↔ ∃ c : K, w = c • z := by
      rw [hk,Submodule.mem_span_singleton]
      exact ⟨fun ⟨c,hc⟩ => ⟨c,f.inj (by rw [map_smul,hz,hc])⟩,fun ⟨c,hc⟩ =>
        ⟨c,by rw [hc,map_smul,hz]⟩⟩
    obtain ⟨e,hT⟩ := Law.toral_splitting hu' hs hn hz' hk'
    exact ⟨hT.cohom⟩
  · have hi : Function.Injective u := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro w hw
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((hk w).mp hw)
      by_cases hn : c = 0
      · rw [hn,zero_smul] at hc
        exact f.inj (by rw [map_zero,hc])
      exact (hh (by rw [← inv_smul_smul₀ hn (p.root a g.root).corootTangent,hc];exact Submodule.smul_mem _ _ (f.mem w))).elim
    exact ⟨Law.Scaled.equiv (e := LinearEquiv.ofBijective u ⟨hi,hs⟩) one_ne_zero hu'⟩

end
end CharTwo.AffineGroup.Flag.Data.CorootBasis
