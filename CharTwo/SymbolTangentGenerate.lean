import CharTwo.SymbolCommonTranslate

/-!
# Generation from parametrized lines on a connected subgroup

A subgroup containing parametrized families in every velocity of
a connected subgroup contains that subgroup. First use the finite
basis of the tangent space to obtain one finite type family, then
apply the common translate argument.
-/
namespace CharTwo.AffineGroup
open scoped Pointwise
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {B H : Subgroup (G.Point K)} {F : G.Flag}

def ParametricVelocity (B : Subgroup (G.Point K)) (v : G.lie) : Prop :=
  ∃ S : Set (G.Point K), Parametrized S ∧ S ⊆ (B : Set (G.Point K)) ∧
    ∀ c : K, Along S (c • v)

theorem ParametricVelocity.sum {ι : Type} {v : ι → G.lie} (s : Finset ι)
    (h : ∀ i ∈ s, ParametricVelocity B (v i)) :
    ∃ S : Set (G.Point K), Parametrized S ∧ S ⊆ (B : Set (G.Point K)) ∧
      ∀ c : ι → K, Along S (∑ i ∈ s, c i • v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_,Parametrized.one G,Set.singleton_subset_iff.mpr B.one_mem,
      fun _ => by rw [Finset.sum_empty]; exact Along.zero (Set.mem_singleton _)⟩
  | @insert i s hi ih =>
    obtain ⟨U,hu,hbu,hU⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨V,hv,hbv,hV⟩ := ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))
    refine ⟨U*V,hu.mul hv,?_,fun c => ?_⟩
    · rintro _ ⟨x,hx,y,hy,rfl⟩
      exact B.mul_mem (hbu hx) (hbv hy)
    · rw [Finset.sum_insert hi]
      obtain ⟨f,hf,hf'⟩ := hU (c i)
      obtain ⟨g,hg,hg'⟩ := hV c
      exact ⟨_,hf.mul hg,fun x => ⟨_,hf' x,_,hg' x,rfl⟩⟩

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem Connected.generate (h : G.Connected (B : Set (G.Point K)))
    (hv : ∀ v ∈ subgroupLie B, ParametricVelocity (B ⊓ H) v) : B ≤ H := by
  let := G.finite_lie
  let b := Module.finBasis K (subgroupLie B)
  obtain ⟨S,hs,hm,hv'⟩ := ParametricVelocity.sum (v := fun i => (b i).val) Finset.univ
    (fun i _ => hv _ (b i).property)
  have hd : SubgroupDirections B S := by
    refine ⟨fun _ hx => (hm hx).1,fun x hx => ?_⟩
    have he := congrArg (subgroupLie B).subtype (b.sum_repr ⟨x,hx⟩)
    rw [map_sum] at he
    simp only [map_smul,Submodule.subtype_apply] at he
    rw [← he]
    exact hv' _
  exact hd.generate h hs fun _ hx => (hm hx).2

omit [Algebra.FiniteType K A] in
theorem Flag.Parameter.velocity {i : F.P} (q : F.Parameter i) (hq : ∀ t, q.u t ∈ B) (c : K) :
    ParametricVelocity B (c • q.vector) := by
  refine ⟨_,q.parametrized,?_,fun b => ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hq x
  · rw [smul_smul]
    exact ⟨_,HasVelocity.parameter q _,fun _ => ⟨_,rfl⟩⟩

omit [IsAlgClosed K] [CharP K 2] in
theorem Torus.velocity {r : ℕ} (T : G.Torus r) (ht : T.τ.range ≤ B)
    {v : G.lie} (hv : v ∈ subgroupLie T.τ.range) : ParametricVelocity B v :=
  ⟨_,T.closed.parametrized,ht,fun c =>
    ⟨_,T.line_velocity ((subgroupLie T.τ.range).smul_mem c hv),fun _ => ⟨_,rfl⟩⟩⟩

theorem Torus.generate {r : ℕ} (T : G.Torus r)
    (h : G.Connected (B : Set (G.Point K))) (ht : T.τ.range ≤ B ⊓ H)
    (hc : T.SelfCentralizing)
    (hw : ∀ i : Lattice r, i ≠ 0 → ∀ v ∈ subgroupLie B, v ≠ 0 → T.Weight i v →
      ParametricVelocity (B ⊓ H) v) : B ≤ H := by
  apply h.generate
  intro x hx
  obtain ⟨S,v,hv,he⟩ := T.ad_expansion_subgroup (ht.trans inf_le_left) hx
  have hf : ∀ i ∈ S, ParametricVelocity (B ⊓ H) (v i) := by
    intro i hi
    obtain ⟨h₀,h₁,h₂⟩ := hv _ hi
    by_cases hn : i = 0
    · subst i
      exact T.velocity ht (hc _ h₀)
    exact hw i hn _ h₂ h₁ h₀
  obtain ⟨U,hu,hm,hd⟩ := ParametricVelocity.sum S hf
  refine ⟨_,hu,hm,fun c => ?_⟩
  rw [← he,Finset.smul_sum]
  exact hd (fun _ => c)

end
end CharTwo.AffineGroup
