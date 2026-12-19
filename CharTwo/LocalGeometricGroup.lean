import CharTwo.LocalSmoothGroup

/-!
# Geometric connectedness from a dense ground field

A proper closed set over any extension yields a nonzero function of
the original coordinate ring vanishing on its ground-field points.
An integral group separated by its ground-field points therefore
remains connected after every algebraically closed extension.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    {G : AffineGroup K A}

theorem Closed.nonzero_coeff {Z : Set (G.Point L)} (hZ : G.Closed Z)
    (hp : ¬Set.univ ⊆ Z) : ∃ a : A, a ≠ 0 ∧ ∀ x : G.Point K, base L x ∈ Z → x.eval a = 0 := by
  obtain ⟨y,_,hy⟩ := Set.not_subset.mp hp
  obtain ⟨f,⟨n,a,c,he⟩,hne,hf⟩ := hZ _ hy
  let t : L ⊗[K] A := ∑ i, c i ⊗ₜ[K] a i
  obtain ⟨u,hu⟩ : ∃ u : L →ₗ[K] K, slice u t ≠ 0 := by
    by_contra! h
    have ht : t = 0 := slice_ext (fun u => (h u).trans (map_zero _).symm)
    apply hne
    calc
      f y = productMap (AlgHom.id K L) y.eval t := by
        simp only [he,t,map_sum,productMap_apply_tmul,AlgHom.id_apply]
      _ = 0 := by rw [ht,map_zero]
  refine ⟨slice u t,hu,?_⟩
  intro x hx
  suffices x.eval (slice u t) = u (f (base L x)) by rw [this,hf _ hx,map_zero]
  simp only [he,t,map_sum,slice_tmul,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change u (c i) * x.eval (a i) = u (c i * algebraMap K L (x.eval (a i)))
  rw [mul_comm (c i),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem separating.geometric [IsDomain A] (h : G.separating) : G.GeometricallyConnected := by
  intro L _ _ _
  refine ⟨⟨1,Set.mem_univ _⟩,?_⟩
  intro U V hu hv hc _
  by_contra! hp
  obtain ⟨a,ha,ha'⟩ := hu.nonzero_coeff hp.1
  obtain ⟨b,hb,hb'⟩ := hv.nonzero_coeff hp.2
  apply mul_ne_zero ha hb
  apply h
  intro x
  rw [map_mul,map_zero]
  rcases hc (Set.mem_univ (base L x)) with hx|hx
  · rw [ha' _ hx,zero_mul]
  · rw [hb' _ hx,mul_zero]

theorem Hull.geometric [Algebra.FiniteType K A] (H : Subgroup (G.Point K))
    (hc : G.Connected (H : Set (G.Point K))) : (scheme H).GeometricallyConnected := by
  let := Hull.domain H hc
  exact (separating H).geometric

end
end CharTwo.AffineGroup
