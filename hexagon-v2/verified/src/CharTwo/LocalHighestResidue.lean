import CharTwo.LocalHighestRank
import CharTwo.LocalResidueModel

/-!
# Cohomology of the highest-root centralizer quotient

For a lower-rank restricted model on the perpendicular Levi subspace
the cohomology is unchanged when the differential of the highest
root is nonzero. In the remaining case a single zero-square variable
is added. These are multiplicative comparisons with the actual
restricted centralizer quotient.
-/

namespace CharTwo.AffineGroup.Flag.Data.CorootBasis
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A W I J : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data} [Fintype I]
    [AddCommGroup W] [Module K W] {P : Law K W J}
    {p : d.RootGroups} {a : F.P} (B : d.CorootBasis I) (g : d.Grade d.roots a)
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (s : G.Smooth)
    (f : G.SubspaceModel P (B.levi p a))

local notation "T" => p.operatorAt g.root
local notation "R" => G.residualLaw (p.vectors a) (p.vectors_square g.root) s
set_option maxHeartbeats 600000

include g h ht f

theorem odd_cohom [Fintype J] (he : ¬B.Even a) : Nonempty ((R).D.H ≃ₐ[K] P.D.H) := by
  have hu : f.incl.range ≤ (T).kernel := f.space.le.trans (B.levi_kernel g h)
  let u := (T).represent f.incl hu
  have hu' : P.Scaled (R) u 1 := residual_scaled s _ hu fun w => by
    rw [f.square,sub_self]
    exact Submodule.zero_mem _
  have hs : Function.Surjective u := (T).represent_onto _ hu (by
    rw [B.centralizer_odd g h ht he,f.space])
  have hk (w : W) : u w = 0 ↔ f.incl w ∈ K ∙ (p.root a g.root).corootTangent := by
    rw [show u w = _ from rfl,Operator.represent_zero]
    exact ⟨fun hm => g.image_middle h ht hm (B.levi_middle p a (f.mem w)),
      fun hm => (Submodule.span_singleton_le_iff_mem _ _).mpr (p.coroot_in g.root) hm⟩
  by_cases hh : (p.root a g.root).corootTangent ∈ B.levi p a
  · obtain ⟨z,hz⟩ := f.obtain_mem hh
    have hz' : P.Toral z := f.toral z (by rw [hz,Root.coroot_square])
      (by rw [hz];exact B.coroot_kernel p _)
    have hn : z ≠ 0 := by
      intro he'
      rw [he',map_zero] at hz
      exact B.coroot_nonzero _ h.support g.high hz.symm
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

theorem even_extension (he : B.Even a) :
    ∃ e : (K × W) ≃ₗ[K] (T).Residue, (R).ZeroExtension P e := by
  let u := (LinearMap.toSpanSingleton K G.lie (p.vectors a)).coprod f.incl
  have huv (c : K) (w : W) : u (c,w) = c • p.vectors a + f.incl w := rfl
  have hur : u.range = B.levi p a ⊔ K ∙ p.vectors a := by
    rw [show u = _ from rfl,LinearMap.range_coprod,← LinearMap.span_singleton_eq_range,f.space,sup_comm]
  have hu : u.range ≤ (T).kernel := by
    rw [B.centralizer g h ht,hur]
    exact le_sup_right
  have hb : Function.Bijective ((T).represent u hu) := by
    refine ⟨(T).represent_inj _ hu ?_,(T).represent_onto _ hu ?_⟩
    · rintro ⟨c,w⟩ hw
      obtain ⟨hc,hw'⟩ := B.even_injective g h ht he (f.mem w) (c := c) hw
      have hw'' := f.inj (hw'.trans (map_zero _).symm)
      rw [hc,hw'']
      rfl
    rw [B.centralizer g h ht,hur]
  refine ⟨_,residual_zero_extension s u hu hb ?_⟩
  intro c w
  have hw := LinearMap.mem_ker.mp (B.levi_kernel g h (f.mem w))
  rw [huv,huv,zero_smul,zero_add,← G.model_rsq,G.model.squareMap_add,G.model.squareMap_smul,
    G.model_rsq,p.vectors_square g.root,smul_zero,zero_add,G.model_rsq,f.square,
    G.model.ad_symm,map_smul,G.model.ad_symm,hw,smul_zero,add_zero,sub_self]
  exact Submodule.zero_mem _

theorem even_cohom [Fintype J] (he : B.Even a) :
    Nonempty ((R).D.H ≃ₐ[K] MvPolynomial Unit P.D.H) := by
  obtain ⟨e,he'⟩ := B.even_extension g h ht s f he
  exact ⟨he'.cohom (Module.Basis.singleton Unit K)⟩

end
end CharTwo.AffineGroup.Flag.Data.CorootBasis
