import CharTwo.VertexDualityLinear

/-!
# Stable polynomial generators from homogeneous pieces

Use a whole basis of each selected degree, even if the original free
normalization has no stable parameter space. The lifts are linear forms.
-/
namespace CharTwo.Canonical.Ambient.Family
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R J σ : Type} [Field K] [CommRing R] [Algebra K R]
    {W : IndexedAlgebra K R ℤ} {ι : J → Type} {a : J → ℕ}
    (b : ∀ j, Module.Basis (ι j) K (W.space (a j)))

def input (i : Sigma ι) : R := (b i.1 i.2).val

theorem input_pure (i : Sigma ι) : input b i ∈ W.space (a i.1) := (b i.1 i.2).property

def lift (σ : Type) (j : J) : W.space (a j) →ₗ[K] PolyRing K σ (Sigma ι) :=
  (b j).constr K (fun k => X ⟨j,k⟩)

theorem lift_basis (σ : Type) (j : J) (k : ι j) : lift b σ j (b j k) = X ⟨j,k⟩ :=
  Module.Basis.constr_basis _ _ _ _

theorem lift_mem (σ : Type) (j : J) (x : W.space (a j)) :
    lift b σ j x ∈ linearForms K σ (Sigma ι) := by
  rw [lift,Module.Basis.constr_apply,Finsupp.sum]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (X_mem _)

theorem lift_pure (σ : Type) (d : ℕ) (j : J) (x : W.space (a j)) :
    lift b σ j x ∈ (polynomials K σ d (fun i : Sigma ι => a i.1)).space (a j) := by
  rw [lift,Module.Basis.constr_apply,Finsupp.sum]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (weighted_X
    (parameters K σ d) (fun i : Sigma ι => a i.1) ⟨j,k⟩)

theorem present_lift (r : σ → R) (j : J) (x : W.space (a j)) :
    present K r (input b) (lift b σ j x) = x.val := by
  have he : (present K r (input b)).toLinearMap.comp (lift b σ j) =
      (W.space (a j)).subtype := by
    apply (b j).ext
    intro k
    change present K r (input b) (lift b σ j (b j k)) = _
    rw [lift_basis,present_X]
    rfl
  exact LinearMap.congr_fun he x

variable {B : Type} [Fintype σ] [Fintype B] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (F : Vertex.Free.Presentation K (fun j x => x ∈ W.space j) d w r g)
    (h0 : ∀ x ∈ W.space 0, ∃ c : K, x = c • (1 : R))

include F h0 in
theorem onto (h : ∀ t, 0 < w t → ∃ j, a j = w t) :
    Function.Surjective (present K r (input b)) := by
  have hg (t : B) : ∃ p, present K r (input b) p = g t := by
    by_cases ht : 0 < w t
    · obtain ⟨j,hj⟩ := h t ht
      have hm : g t ∈ W.space (a j) := by rw [hj]; exact F.generator t
      exact ⟨lift b σ j ⟨g t,hm⟩,present_lift b r j _⟩
    have hm := F.generator t
    rw [Nat.eq_zero_of_not_pos ht,Nat.cast_zero] at hm
    obtain ⟨c,hc⟩ := h0 _ hm
    exact ⟨c • 1,by rw [map_smul,map_one,hc]⟩
  choose p hp using hg
  intro x
  refine ⟨∑ t, C (F.coord t x) * p t,?_⟩
  rw [map_sum]
  refine Eq.trans ?_ (F.combine_coord x)
  change _ = ∑ t, aeval r (F.coord t x) * g t
  exact Finset.sum_congr rfl fun t _ => by rw [map_mul,present_C,hp]

end
end CharTwo.Canonical.Ambient.Family
