import CharTwo.PerpLine

/-!
# A zero-square variable before passing to the centralizer quotient

The direct product law on a line times the perpendicular subspace
is realized inside the original associative algebra. The negative root
vector is used in this auxiliary presentation even when the surviving
line of the actual quotient is the positive one.
-/
namespace CharTwo.Local.Law
noncomputable section
set_option autoImplicit false
variable {K W U I J : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] [Fintype I] [Fintype J]
    {P : Law K W I} {S : Law K U J} {n : ℕ}

theorem Domain.toral_or_zero (ih : P.Domain n)
    {u : W →ₗ[K] U} (h : P.Scaled S u 1) (hs : Function.Surjective u)
    {z : W} (hz : P.Toral z) (hk : ∀ w, u w = 0 ↔ ∃ c : K, w = c • z) :
    S.Domain n ∧ Module.finrank K W ≤ Module.finrank K U + 1 ∧
      (z = 0 → Module.finrank K W = Module.finrank K U) := by
  by_cases hn : z = 0
  · have hi : Function.Injective u := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro w hw
      obtain ⟨c,rfl⟩ := (hk w).mp hw
      rw [hn,smul_zero]
    have he := (LinearEquiv.ofBijective u ⟨hi,hs⟩).finrank_eq
    exact ⟨ih.map h ⟨hi,hs⟩,he.le.trans (Nat.le_succ _),fun _ => he⟩
  obtain ⟨e,he⟩ := toral_splitting h hs hn hz hk
  let := Module.Finite.of_basis S.basis
  have hd := e.finrank_eq
  rw [Module.finrank_prod,Module.finrank_self] at hd
  exact ⟨ih.of_equiv he.cohom,by omega,fun h' => (hn h').elim⟩

end
end CharTwo.Local.Law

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

omit [Infinite K] [Algebra.FiniteType K A] [Fintype J] in
include f in
theorem flat_size : Module.finrank K W = Module.finrank K (d.flatSpace a) := by
  rw [← f.space]
  exact (LinearEquiv.ofInjective _ f.inj).finrank_eq

omit [Infinite K] in
theorem build_law {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (u : V →ₗ[K] G.lie) (hi : Function.Injective u) (q : V → V)
    (hs : ∀ v, G.rsq (u v) = u (q v)) :
    ∃ Q : Law K V (Fin (Module.finrank K V)), ∀ v, Q.sq v = q v := by
  let i := G.model.incl.comp u
  have hq (v) : i (q v) = i v * i v := by
    rw [show i = _ from rfl,LinearMap.comp_apply,← hs,← G.model_rsq,G.model.incl_squareMap]
    rfl
  let M : Restricted K V G.Aug (Fin (Module.finrank K V)) :=
    ⟨Module.finBasis K V,i,G.model.inj.comp hi,fun v => ⟨_,hq v⟩⟩
  refine ⟨M.law,fun v => M.inj ?_⟩
  exact (M.incl_squareMap v).trans (hq v).symm

include g h f

omit [Fintype J] in
theorem with_line [Module.Finite K W] :
    ∃ Q : Law K (K × W) (Fin (Module.finrank K (K × W))),
      ∀ c w, Q.sq (c,w) = (0,P.sq w) := by
  let u := (LinearMap.toSpanSingleton K G.lie (p.vectors a)).coprod f.incl
  have he (c : K) (w) : u (c,w) = c • p.vectors a + f.incl w := rfl
  have hi : Function.Injective u := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨c,w⟩ hv
    rw [he] at hv
    have h₀ := congrArg (d.weightProj (-a)) hv
    rw [map_add,map_smul,d.weightProj_same (p.vectors_weight g.root),
      d.flat_middle a (f.mem w) _ (by rw [neg_pair,g.two];decide),add_zero,map_zero] at h₀
    have hc := (smul_eq_zero.mp h₀).resolve_right (h.vector_ne g.root)
    rw [hc,zero_smul,zero_add] at hv
    rw [hc,f.inj (hv.trans (map_zero _).symm)]
    rfl
  have hq (z : K × W) : G.rsq (u z) = u (0,P.sq z.2) := by
    obtain ⟨c,w⟩ := z
    have h₀ : G.model.ad (p.vectors a) (f.incl w) = 0 := g.flat_killed h (f.mem w)
    rw [he,he,zero_smul,zero_add,← G.model_rsq,G.model.squareMap_add,G.model.squareMap_smul,
      G.model_rsq,p.vectors_square g.root,smul_zero,zero_add,G.model_rsq,f.square,
      G.model.ad_symm,map_smul,G.model.ad_symm,h₀,smul_zero,add_zero]
  obtain ⟨Q,hQ⟩ := build_law u hi (fun z => (0,P.sq z.2)) hq
  exact ⟨Q,fun c w => hQ (c,w)⟩

omit [Fintype J] h in
theorem flat_toral : ∃ z : W, f.incl z = (r).corootTangent ∧ P.Toral z ∧
    ∀ w, f.incl w ∈ K ∙ (r).corootTangent ↔ ∃ c : K, w = c • z := by
  obtain ⟨z,hz⟩ := f.obtain_mem (g.coroot_flat (r))
  have ht' : P.Toral z := f.toral z (by rw [hz,Root.coroot_square])
    (by rw [hz];exact g.coroot_central p)
  refine ⟨z,hz,ht',fun w => ?_⟩
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c,hc⟩ => ⟨c,f.inj (by rw [map_smul,hz,hc])⟩,fun ⟨c,hc⟩ =>
    ⟨c,by rw [hc,map_smul,hz]⟩⟩

end
end CharTwo.AffineGroup.Flag.Data.DominantRoot
