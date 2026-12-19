import CharTwo.SymbolRegularMinor

/-!
# Two disjoint unipotent orbit spaces

If the weights i and j differ and the first has no greater height,
the lower translates at i span a space disjoint from the span of the
upper translates at j. This remains true when the heights coincide.
-/
namespace CharTwo.Symbol.Weights.Split
noncomputable section
set_option autoImplicit false

variable {K H Λ M : Type} [Field K] [Group H] [AddCommGroup M] [Module K M]
  {W : Weights K H Λ} {π : Action K H M} (s : W.Split π) {i j : Λ} {x y : M}

def translates (π : Action K H M) (U : Set H) (x : M) : Submodule K M :=
  Submodule.span K {y | ∃ g ∈ U, π g x = y}

theorem translate_mem {U : Set H} {g : H} (hg : g ∈ U) :
    π g x ∈ translates π U x := Submodule.subset_span ⟨g,hg,rfl⟩

theorem disjoint_orbits (up : s.Raises) (down : s.Lowers)
    (hx : x ∈ W.eig π i) (hy : y ∈ W.eig π j) (hne : i ≠ j) (hle : W.ht i ≤ W.ht j) :
    Disjoint (translates π W.lower x) (translates π W.upper y) := by
  have hl (k : Λ) (hk : k ≠ i) (hl : W.ht i ≤ W.ht k) :
      translates π W.lower x ≤ (s.proj k).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    have h := down g hg _ _ hx k hl
    rwa [map_sub,s.proj_other hk hx,sub_zero] at h
  have hr (k : Λ) (hk : k ≠ j) (hr : W.ht k ≤ W.ht j) :
      translates π W.upper y ≤ (s.proj k).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    have h := up g hg _ _ hy k hr
    rwa [map_sub,s.proj_other hk hy,sub_zero] at h
  apply Submodule.disjoint_def.mpr
  intro v hv hv'
  apply s.zero_of_proj
  intro k
  by_cases hi : k = i
  · subst k
    exact hr _ hne hle hv'
  rcases le_or_gt (W.ht i) (W.ht k) with h|h
  · exact hl k hi h hv
  · exact hr k (fun he => h.not_ge (he.symm ▸ hle)) (h.le.trans hle) hv'

end
end CharTwo.Symbol.Weights.Split

namespace CharTwo.AffineGroup.Flag
open Symbol Weights.Split
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {w : Module.End ℤ F.P} {z : G.Point K}

theorem finite_translates (U : Set (G.Point K)) (x : A) :
    Module.Finite K (translates G.regularL U x) := by
  let := Vertex.orbit_finite G x
  apply Submodule.finiteDimensional_of_le (S₂ := Vertex.orbitSpan G x)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,-,rfl⟩
  exact Submodule.subset_span ⟨g,rfl⟩

variable [Infinite K]

theorem Implements.height_move (hz : F.Implements z w) (hd : F.DenseProduct)
    (h : d.ContractsBoth) (hu : ∀ u ∈ F.U, z⁻¹*u*z ∈ F.U)
    {j : F.P} {y : A} (hy : y ∈ d.weights.eig G.regularL j) (hn : y ≠ 0)
    (hne : w j ≠ j) : d.height j < d.height (w j) := by
  let x := G.regularL z y
  have hx : x ∈ d.weights.eig G.regularL (w j) := hz.weight hy
  by_contra! hle
  have hdis := d.regular_split.disjoint_orbits (h.raises _ (regular_coefficients G))
    (h.lowers _ (regular_coefficients G)) hx hy hne hle
  let _ := finite_translates d.weights.lower x
  obtain ⟨u,hu',t,ht,v,hv,hm⟩ := hd.minor (regular_coefficients G) hdis z
  have he : G.regularL v⁻¹ x = 0 := by
    apply hm
    · exact translate_mem (unipotents_inv hv)
    rw [← mul_apply_eq_comp,← map_mul,mul_assoc,mul_inv_cancel_right,← mul_assoc,map_mul,
      mul_apply_eq_comp,(d.weights.mem_eig _).mp hx t ht,map_smul]
    apply Submodule.smul_mem
    change G.regularL _ (G.regularL z y) ∈ _
    rw [← mul_apply_eq_comp,← map_mul]
    exact translate_mem (hu u hu')
  apply hn
  have h₁ := congrArg (G.regularL (z⁻¹*v)) he
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right,map_zero] at h₁
  change G.regularL z⁻¹ (G.regularL z y) = 0 at h₁
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at h₁

end
end CharTwo.AffineGroup.Flag
