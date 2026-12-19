import CharTwo.LocalTorusLines

/-!
# Two eigenlines in one solvable orbit have the same character

Take the orbit span of the first line. Lie-Kolchin gives an invariant
hyperplane in it, which misses the whole orbit. The one-dimensional
quotient therefore carries the character of either eigenline.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup V] [Module K V] [Module.Finite K V]
    {G : AffineGroup K A} {π : Action K (G.Point K) V} {B : Subgroup (G.Point K)}
    {y : V}

theorem SolvableConnected.orbit_hyperplane (h : G.SolvableConnected B)
    (reg : Flag.RegularCoefficients π) (hy : y ≠ 0) :
    ∃ M : Submodule K V, y ∉ M ∧ (∀ g ∈ B, ∀ v ∈ M, π g v ∈ M) ∧
      ∀ g ∈ B, ∃ c : K, π g y - c • y ∈ M := by
  let ρ := π.comp B.subtype
  let S := Submodule.span K (Set.range fun b : B => ρ b y)
  have hs : Weights.Stable ρ S := by
    intro g
    change S ≤ S.comap (ρ g)
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact Submodule.subset_span ⟨g*b,by dsimp only;rw [map_mul,mul_apply_eq_comp]⟩
  have hyS : y ∈ S := Submodule.subset_span ⟨1,by dsimp only;rw [map_one,one_apply_eq_self]⟩
  let Y : S := ⟨y,hyS⟩
  let : Nontrivial S := ⟨Y,0,fun h => hy (congrArg Subtype.val h)⟩
  obtain ⟨e,he,hk⟩ := h.hyperplane ((reg.onSubgroup B).restrict hs)
  let M := e.ker.map S.subtype
  have hm : Weights.Stable ρ M := hs.map_subtype hk
  have hn : y ∉ M := by
    intro h'
    have hle : S ≤ M := Submodule.span_le.mpr (by rintro _ ⟨b,rfl⟩;exact hm b _ h')
    apply he
    apply LinearMap.ext
    intro z
    obtain ⟨u,hu,heq⟩ := hle z.property
    have hh : u = z := Subtype.ext heq
    exact LinearMap.mem_ker.mp (hh ▸ hu)
  have hn' : e Y ≠ 0 := fun h' => hn ⟨Y,LinearMap.mem_ker.mpr h',rfl⟩
  refine ⟨M,hn,fun g hg => hm ⟨g,hg⟩,fun g hg => ?_⟩
  let Z := hs.restrict ⟨g,hg⟩ Y
  let c := e Z / e Y
  exact ⟨c,Z-c • Y,LinearMap.mem_ker.mpr (by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn',sub_self]),rfl⟩

namespace Torus
variable {r : ℕ} (T : G.Torus r) (s : T.testWeights.Split π) {i j : Lattice r}

theorem one_orbit_index (h : G.SolvableConnected B) (ht : T.τ.range ≤ B)
    (reg : Flag.RegularCoefficients π) (hy : y ≠ 0) (hw : y ∈ T.testWeights.eig π i)
    {g b : G.Point K} (hg : g ∈ B) (hb : b ∈ B) (c : K)
    (he : π g y = c • π b (s.proj j (π g y))) : j = i := by
  obtain ⟨M,hn,hs,hm⟩ := h.orbit_hyperplane reg hy
  by_contra hne
  obtain ⟨d,hd⟩ := hm g hg
  have hv := s.proj_mem (S := M) (fun t h' => hs t (ht h')) hd j
  rw [map_sub,map_smul,s.proj_other hne hw,smul_zero,sub_zero] at hv
  apply hn
  have hh := hs g⁻¹ (B.inv_mem hg) _ (show π g y ∈ M by
    rw [he];exact M.smul_mem c (hs b hb _ hv))
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at hh

end Torus
end
end CharTwo.AffineGroup
