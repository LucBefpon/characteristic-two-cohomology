import CharTwo.SymbolOrbitDensity
import CharTwo.SmoothDomain

/-!
# Each extremal weight line admits a detecting functional

Projection to the initial weight on the triangular set takes values
in the distinguished line. Density extends this to all translates.
Conjugating by a normalizer representative gives a single functional
detecting every nonzero limit in any prescribed extremal weight.
-/
namespace CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
open Point CharTwo.Lattice Symbol Polynomial Path Path.Scaled
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup V] [Module K V] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {π : Action K (G.Point K) V} {i j : F.P}
    {x y : V} (H : d.ExtremeOrbit π i x) (red : G.Reductive) (hc : F.T.SelfCentralizing)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem triangular_projection {g : G.Point K} (hg : g ∈ triangular d π x) :
    ∃ c : K, H.split.proj i (π g x) = c • x := by
  obtain ⟨_,⟨v,hv,_,⟨t,rfl⟩,rfl⟩,u,hu,rfl⟩ := hg
  change F.Contracts _ v at hv
  have he := hv.strict d H.split H.regular H.weight i le_rfl
  rw [map_sub,H.split.proj_same H.weight,sub_eq_zero] at he
  exact ⟨_,by rw [map_mul,mul_apply_eq_comp,show π u x = x from hu,map_mul,
    mul_apply_eq_comp,H.weight _ ⟨t,rfl⟩,map_smul,map_smul,he]⟩

include red hc

theorem annihilates (e : V →ₗ[K] K) (he : e x = 0) (g : G.Point K) :
    e (H.split.proj i (π g x)) = 0 := by
  let _ := red.domain
  obtain ⟨b,hb⟩ := H.regular (e.comp (H.split.proj i)) x
  have h₀ : b = 0 := by
    apply (H.directions red hc).dense
    intro u hu
    obtain ⟨c,hh⟩ := H.triangular_projection hu
    rw [hb,LinearMap.comp_apply,hh,map_smul,he,smul_zero]
  exact (hb g).symm.trans (by rw [h₀,map_zero])

include H in
theorem initial_detect (e : V →ₗ[K] K) (he : e x = 1) (hy : y ∈ d.weights.eig π i)
    (hl : InOrbit π x y) (hz : e y = 0) : y = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  let u := f - f x • e
  have hu : u x = 0 := by
    rw [show u = _ from rfl,LinearMap.sub_apply,LinearMap.smul_apply,he,smul_eq_mul,mul_one,sub_self]
  have hv : u y = 0 := by
    rw [← H.split.proj_same hy]
    obtain ⟨g,c,rfl⟩ := hl
    rw [map_smul,map_smul,H.annihilates red hc u hu,smul_zero]
  simpa only [u,LinearMap.sub_apply,LinearMap.smul_apply,hz,smul_zero,sub_zero] using hv

include H in
theorem detector (hy : y ∈ d.weights.eig π j) (hn : y ≠ 0) (hl : OrbitLimit π x y) :
    ∃ e : V →ₗ[K] K, ∀ z ∈ d.weights.eig π j, z ≠ 0 → OrbitLimit π x z → e z ≠ 0 := by
  obtain ⟨g,w,c,hg,hg',he⟩ := H.fixed _ _ hy hn hl
  have hw : j = w i := by
    by_contra hh
    apply hn
    have hu : y ∈ d.weights.eig π (w i) := he.symm ▸ (d.weights.eig π _).smul_mem c (hg.eigen H.weight)
    rw [← H.split.proj_same hy,H.split.proj_other hh hu]
  obtain ⟨e,h₁⟩ := Module.Projective.exists_dual_eq_one K H.nonzero
  refine ⟨e.comp (π g⁻¹),fun z hz hz' h₂ he' => ?_⟩
  have hu := hg'.eigen hz
  change π g⁻¹ z ∈ d.weights.eig π (w.symm j) at hu
  rw [hw,LinearEquiv.symm_apply_apply] at hu
  have hm : InOrbit π x (π g⁻¹ z) := by
    obtain ⟨n,_,c,_,_,rfl⟩ := H.fixed _ _ hz hz' h₂
    exact ⟨g⁻¹*n,c,by rw [map_smul,map_mul,mul_apply_eq_comp]⟩
  have hh := H.initial_detect red hc e h₁ hu hm he'
  apply hz'
  have heq := congrArg (π g) hh
  rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,map_zero] at heq

end
end CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
