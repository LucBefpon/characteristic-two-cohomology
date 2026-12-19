import CharTwo.VertexDualityBridge

/-!
# Dependence on the choice of fundamental classes

For fixed graded polynomial presentation, all degree-compatible module
comparisons differ by a unique nonzero scalar.  The two source module
structures may be supplied independently.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P R : Type} [Field K] [CommRing P] [Algebra K P]
    [CommRing R] [Algebra K R] [Algebra P R]
    {U : IndexedAlgebra K P ℤ} {W : IndexedAlgebra K R ℤ}
    {n D s : ℕ} {w : Omega W D D} (hw : Generates w) (N : Internal W)
    [Nontrivial R] (h0 : ∀ x ∈ W.space 0, ∃ c : K, x = c • (1 : R))
    {M M' : Module R (sections W D)} (hM : SectionMultiplication M)
    (hM' : SectionMultiplication M')
    (u v : sections W D ≃ₗ[K] Ext K P R n)
    (hu : ∀ (a : R) z, u (sectionScale M a z) = mult a (u z))
    (hv : ∀ (a : R) z, v (sectionScale M' a z) = mult a (v z))
    (huD : ∀ (j : ℤ) z, u z ∈ degree U W n (j-s) ↔ concentrated j z)
    (hvD : ∀ (j : ℤ) z, v z ∈ degree U W n (j-s) ↔ concentrated j z)

include hw N h0 hM hM' hu hv huD hvD in
theorem unique_scalar : ∃! c : K, c ≠ 0 ∧ ∀ y, v y = c • u y := by
  let z := hw.sectionsEquiv N 1
  have hz : concentrated D z := (hw.section_generator N).2
  have hz' : z.val D = w := (hw.section_generator N).1
  have hn : z ≠ 0 := fun e => one_ne_zero
    ((hw.sectionsEquiv N).injective (e.trans (map_zero _).symm))
  have hu' : u z ≠ 0 := fun e => hn (u.injective (e.trans (map_zero u).symm))
  obtain ⟨y,hy⟩ := u.surjective (v z)
  have hcy : concentrated D y := (huD D _).mp (by rw [hy]; exact (hvD D _).mpr hz)
  obtain ⟨c,hc⟩ := (hw.scalar_bijective h0).2 (y.val D)
  have hey : y = c • z := by
    apply Subtype.ext
    funext i
    change y.val i = c • z.val i
    by_cases hi : i = (D : ℤ)
    · subst i
      rw [hz']
      exact hc.symm
    rw [hcy i hi,hz i hi,smul_zero]
  have e : v z = c • u z := by rw [←hy,hey,map_smul]
  have hcn : c ≠ 0 := by
    intro he
    rw [he,zero_smul] at e
    exact hn (v.injective (e.trans (map_zero v).symm))
  have gen (a : R) : sectionScale M a z = hw.sectionsEquiv N a := by
    rw [hM.unique (hw.section_multiplication N) N a z]
    let := hw.sectionModule N
    have h := (map_smul (hw.moduleEquiv N) a (1 : R)).symm
    rw [smul_eq_mul,mul_one] at h
    exact h
  refine ⟨c,⟨hcn,?_⟩,fun t ht => ?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := (hw.sectionsEquiv N).surjective x
    rw [←gen,hu,hM.unique hM' N,hv,e]
    exact map_smul ((mult a).restrictScalars K) c (u z)
  exact smul_left_injective K hu' ((ht.2 z).symm.trans e)

end
end CharTwo.Canonical.Ambient
