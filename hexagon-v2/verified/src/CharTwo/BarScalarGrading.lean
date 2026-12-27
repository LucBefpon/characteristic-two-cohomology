import CharTwo.BarScalarComparison

/-!
# Grading under arbitrary field extensions

The isomorphism on cohomology intertwines the projections onto
cochains of a specified length. Thus each graded summand extends
as a vector space and the full algebra isomorphism is graded.
-/

namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L] [CharP L 2] (s : G.Smooth)

theorem scalarH_component (q : ℕ) (x : G.H) :
    Bar.component L (G.extendField L).Aug q (G.scalarH L s x) =
      G.scalarH L s (Bar.component K G.Aug q x) := by
  rw [G.scalarH_eq_bar,G.scalarBarH_component]

theorem scalarH_mem_iff (q : ℕ) (x : G.H) :
    G.scalarH L s x ∈ (G.extendField L).Hq q ↔ x ∈ G.Hq q := by
  constructor
  · intro hx
    have he : Bar.component K G.Aug q x = x :=
      (G.scalarH_extends L s).injective
        ((G.scalarH_component L s q x).symm.trans (Bar.component_same hx))
    rw [← he]
    exact Bar.component_mem _ _ _ _
  · intro hx
    rw [G.scalarH_eq_bar]
    exact G.scalarBarH_degree L hx

section
omit [CharP K 2] [CharP L 2]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    (e : L ⊗[K] R ≃ₐ[L] S) (f : Module.End K R) (g : Module.End L S)

private theorem commute_projection (h : ∀ x, e ((1:L) ⊗ₜ[K] f x) = g (e ((1:L) ⊗ₜ[K] x)))
    (z : L ⊗[K] R) : e (f.baseChange L z) = g (e z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul,← Scalar.smul_one,map_smul,h,← Scalar.smul_one L c x,
      map_smul,map_smul]

private theorem grade_iff (M : Submodule K R) (N : Submodule L S)
    (hf : ∀ x, f x ∈ M) (hg : ∀ x ∈ N, g x = x)
    (h : ∀ z, e (f.baseChange L z) = g (e z))
    (hm : ∀ x ∈ M, e ((1:L) ⊗ₜ[K] x) ∈ N)
    (z : L ⊗[K] R) : e z ∈ N ↔ z ∈ M.baseChange L := by
  rw [Submodule.baseChange_eq_span]
  constructor
  · intro hz
    have he : f.baseChange L z = z := e.injective ((h z).trans (hg _ hz))
    rw [← he]
    clear he hz
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul c x =>
      rw [LinearMap.baseChange_tmul,← Scalar.smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hf x,rfl⟩)
  · intro hz
    induction hz using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x,hx,rfl⟩ := hx
      exact hm x hx
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end

theorem extendH_component (q : ℕ) (z : L ⊗[K] G.H) :
    G.extendH L s ((Bar.component K G.Aug q).baseChange L z) =
      Bar.component L (G.extendField L).Aug q (G.extendH L s z) := by
  refine commute_projection L (G.extendH L s) (Bar.component K G.Aug q)
    (Bar.component L (G.extendField L).Aug q) ?_ z
  intro x
  rw [G.extendH_one,G.extendH_one,G.scalarH_component]

theorem extendH_mem_iff (q : ℕ) (z : L ⊗[K] G.H) :
    G.extendH L s z ∈ (G.extendField L).Hq q ↔ z ∈ (G.Hq q).baseChange L := by
  refine grade_iff L (G.extendH L s) (Bar.component K G.Aug q)
    (Bar.component L (G.extendField L).Aug q) _ _
    (fun x => Bar.component_mem K G.Aug x q) (fun _ hx => Bar.component_same hx)
    (G.extendH_component L s q) ?_ z
  intro x hx
  rw [G.extendH_one,G.scalarH_mem_iff]
  exact hx

theorem extendH_degree (q : ℕ) :
    ((G.Hq q).baseChange L).map (G.extendH L s).toLinearMap = (G.extendField L).Hq q := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (G.extendH_mem_iff L s q z).mpr hz
  · intro hx
    obtain ⟨z,rfl⟩ := (G.extendH L s).surjective x
    exact ⟨z,(G.extendH_mem_iff L s q z).mp hx,rfl⟩

end
end CharTwo.AffineGroup
