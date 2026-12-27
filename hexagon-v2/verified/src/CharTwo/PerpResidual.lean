import CharTwo.PerpExtension

/-!
# Residual cohomology for arbitrary central lattice

The shifted perpendicular law maps onto the residual law after adding
one zero-square variable precisely in the two exceptional cases.
The kernel is spanned by a toral element, possibly zero.
-/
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

set_option maxHeartbeats 600000
include g h f

theorem plain_residual {v : F.Y} (hv : Lattice.pair a v = 1)
    (hn : (r).corootTangent ≠ 0) (hc : F.T.SelfCentralizing)
    (ih : P.Domain (d.lowerD a)) :
    (R).Domain (d.lowerD a) ∧
      Module.finrank K (d.flatSpace a) ≤ Module.finrank K (T).Residue + 1 := by
  let u := (g.shifted h).comp f.incl
  have hk : u.range ≤ (T).kernel := by
    rintro _ ⟨w,rfl⟩
    exact g.shifted_flat h (f.mem w)
  let t := (T).represent u hk
  have hl : P.Scaled (R) t 1 := residual_scaled s _ hk fun w => by
    change G.rsq (g.shifted h (f.incl w)) - g.shifted h (f.incl (P.sq w)) ∈ (T).image
    rw [← f.square]
    exact g.flat_square h (f.mem w)
  have hs : Function.Surjective t := by
    apply (T).represent_onto
    apply g.centralizer_span h hc le_sup_left _ (Submodule.mem_sup_left (g.primitive_vector p hv))
      (fun he => (hn he).elim)
    intro x hx
    obtain ⟨w,rfl⟩ := f.obtain_mem hx
    exact Submodule.mem_sup_right ⟨w,rfl⟩
  obtain ⟨z,_,hz,he⟩ := g.flat_toral (p := p) f
  have ht' (w) : t w = 0 ↔ ∃ c : K, w = c • z :=
    ((T).represent_zero _ _ _).trans ((g.shifted_image_iff h (f.mem w)).trans (he w))
  obtain ⟨hd,hr,_⟩ := ih.toral_or_zero hl hs hz ht'
  exact ⟨hd,by rwa [← flat_size f]⟩

theorem line_residual {y : G.lie} (hy : g.Line h y) (ih : P.Domain (d.lowerD a)) :
    (R).Domain (1 + d.lowerD a) ∧
      Module.finrank K (d.flatSpace a) ≤ Module.finrank K (T).Residue ∧
      ((r).corootTangent = 0 →
        1 + Module.finrank K (d.flatSpace a) = Module.finrank K (T).Residue) := by
  let := Module.Finite.of_basis P.basis
  obtain ⟨Q,hQ⟩ := g.with_line h f
  have hq : Q.ZeroExtension P (LinearEquiv.refl K (K × W)) := hQ
  have ih' := ih.zero_sum hq
  rw [Module.finrank_self] at ih'
  let u := (LinearMap.toSpanSingleton K G.lie y).coprod ((g.shifted h).comp f.incl)
  have he (c : K) (w : W) : u (c,w) = c • y + g.shifted h (f.incl w) := rfl
  have hk : u.range ≤ (T).kernel := by
    rintro _ ⟨⟨c,w⟩,rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ c hy.kernel) (g.shifted_flat h (f.mem w))
  let t := (T).represent u hk
  have hl : Q.Scaled (R) t 1 := by
    apply residual_scaled s _ hk
    rintro ⟨c,w⟩
    rw [he,hQ,he,zero_smul,zero_add,← f.square,← G.model_rsq,G.model.squareMap_add,
      G.model.squareMap_smul,G.model_rsq,hy.square,smul_zero,zero_add,G.model_rsq,
      G.model.ad_symm,map_smul,G.model.ad_symm,add_sub_right_comm]
    exact Submodule.add_mem _ (g.flat_square h (f.mem w)) (Submodule.smul_mem _ _ (hy.central _ (f.mem w)))
  have hs : Function.Surjective t := by
    apply (T).represent_onto
    apply hy.span _ le_sup_left
    · intro x hx
      obtain ⟨w,rfl⟩ := f.obtain_mem hx
      exact Submodule.mem_sup_right ⟨(0,w),by rw [he,zero_smul,zero_add]⟩
    exact Submodule.mem_sup_right ⟨(1,0),by rw [he,one_smul,map_zero,map_zero,add_zero]⟩
  obtain ⟨z,hz,hz',he'⟩ := g.flat_toral (p := p) f
  have ht' (w) : t w = 0 ↔ ∃ c : K, w = c • ((0:K),z) := by
    obtain ⟨b,w⟩ := w
    rw [show t = _ from rfl,Operator.represent_zero,he]
    constructor
    · intro h₁
      have hb := hy.independent b _ (f.mem w) h₁
      rw [hb,zero_smul,zero_add] at h₁
      obtain ⟨c,hc⟩ := (he' w).mp ((g.shifted_image_iff h (f.mem w)).mp h₁)
      exact ⟨c,by rw [hb,hc,Prod.smul_mk,smul_zero]⟩
    rintro ⟨c,hc⟩
    rw [Prod.smul_mk,smul_zero,Prod.mk.injEq] at hc
    rw [hc.1,zero_smul,zero_add]
    exact (g.shifted_image_iff h (f.mem w)).mpr ((he' w).mpr ⟨c,hc.2⟩)
  have htq : Q.Toral ((0:K),z) := by
    rintro c ⟨b,w⟩
    rw [Prod.smul_mk,Prod.mk_add_mk,hQ,hQ,hz',Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add]
  obtain ⟨hd,hr,h₀⟩ := ih'.toral_or_zero hl hs htq ht'
  rw [Module.finrank_prod,Module.finrank_self,flat_size f] at hr
  change 1 + Module.finrank K (d.flatSpace a) ≤ Module.finrank K (T).Residue + 1 at hr
  refine ⟨hd,by omega,fun h₁ => ?_⟩
  have hh : z = 0 := f.inj (by rw [hz,h₁,map_zero])
  have hd' := h₀ (by rw [hh];rfl)
  rwa [Module.finrank_prod,Module.finrank_self,flat_size f] at hd'

end
end CharTwo.AffineGroup.Flag.Data.DominantRoot
