import CharTwo.LocalPrimary

/-!
# Diagonalizing a torus together with a power of one commuting element

Regularity of the matrix coefficients gives a Laurent expansion on
the actual torus. A commuting endomorphism preserves all the terms
of that expansion on each of its eigenspaces.
-/

namespace CharTwo.AffineGroup.Torus
noncomputable section
open CharTwo.Lattice Symbol
open scoped TensorProduct
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r n : ℕ} (T : G.Torus r)
    {π : Action K (G.Point K) V} (b : Module.Basis (Fin n) K V)
    (reg : Flag.RegularCoefficients π)

include b reg in
theorem weight_expansion [Infinite K] (x : V) :
    ∃ (S : Finset (Lattice r)) (v : Lattice r → V),
      (∀ t, ∑ i ∈ S, (character i t : K) • v i = π (T.τ t) x) ∧
      (∀ i ∈ S, ∀ t, π (T.τ t) (v i) = (character i t : K) • v i) ∧
      ∑ i ∈ S, v i = x := by
  choose a ha using fun i : Fin n => reg (b.coord i) x
  obtain ⟨S,v,hv⟩ := T.expand (∑ i, b i ⊗ₜ[K] a i)
  have he (t : TorusPoints K r) : ∑ i ∈ S, (character i t : K) • v i = π (T.τ t) x := by
    rw [hv S (Finset.Subset.refl _)]
    simp only [map_sum,Bar.FiniteGroup.slice_simple,AlgHom.toLinearMap_apply,ha,
      Module.Basis.coord_apply]
    exact b.sum_repr _
  refine ⟨S,v,he,fun i hi u => ?_,?_⟩
  · apply coefficient_eq (K := K) S (fun j => π (T.τ u) (v j))
      (fun j => (character j u : K) • v j) _ i hi
    intro t
    calc
      _ = π (T.τ u) (∑ j ∈ S, (character j t : K) • v j) := by simp only [map_sum,map_smul]
      _ = π (T.τ (u*t)) x := by rw [he,map_mul,map_mul,mul_apply_eq_comp]
      _ = _ := by
        rw [← he, mul_comm u]
        exact Finset.sum_congr rfl fun j _ => by rw [character_mul, Units.val_mul, mul_smul]
  · simpa only [character_one,Units.val_one,one_smul,map_one,one_apply_eq_self] using he 1

theorem choose_basis (S : Set V) (hs : ⊤ ≤ Submodule.span K S)
    (b : Module.Basis (Fin n) K V) :
    ∃ b' : Module.Basis (Fin n) K V, ∀ i, b' i ∈ S := by
  obtain ⟨B,hb,he,hi⟩ := exists_linearIndependent K S
  have hspan : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : ↥B → V)) := by
    rw [Subtype.range_coe,he]
    exact hs
  let e := Module.Basis.mk hi hspan
  refine ⟨e.reindex (e.indexEquiv b),fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  have h (j : B) : e j ∈ S := by
    rw [show e j = j.val from congrFun (Module.Basis.coe_mk hi hspan) j]
    exact hb j.property
  exact h _

include reg in
theorem simultaneous_basis [Infinite K] (c : G.Point K)
    (hc : c ∈ Subgroup.centralizer (T.τ.range : Set (G.Point K)))
    (hs : ⊤ ≤ Submodule.span K {v : V | ∃ a : K, π c v = a • v})
    (b : Module.Basis (Fin n) K V) :
    ∃ (b' : Module.Basis (Fin n) K V) (w : Fin n → Lattice r),
      (∀ i t, π (T.τ t) (b' i) = (character (w i) t : K) • b' i) ∧
      ∀ i, ∃ a : K, π c (b' i) = a • b' i := by
  let S := {v : V | (∃ w : Lattice r, ∀ t, π (T.τ t) v = (character w t : K) • v) ∧
      ∃ a : K, π c v = a • v}
  have hspan : ⊤ ≤ Submodule.span K S := by
    refine hs.trans (Submodule.span_le.mpr ?_)
    rintro x ⟨a,hx⟩
    obtain ⟨s,v,he,hw,hv⟩ := T.weight_expansion b reg x
    rw [← hv]
    refine Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨⟨i,hw i hi⟩,a,?_⟩
    apply coefficient_eq (K := K) s (fun j => π c (v j)) (fun j => a • v j) _ i hi
    intro t
    calc
      _ = π c (∑ j ∈ s, (character j t : K) • v j) := by simp only [map_sum,map_smul]
      _ = a • π (T.τ t) x := by
        rw [he,← mul_apply_eq_comp,← map_mul,← Subgroup.mem_centralizer_iff.mp hc _ ⟨t,rfl⟩,
          map_mul,mul_apply_eq_comp,hx,map_smul]
      _ = _ := by
        rw [← he,Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  obtain ⟨b',hb'⟩ := choose_basis S hspan b
  choose w hw using fun i => (hb' i).1
  exact ⟨b',w,hw,fun i => (hb' i).2⟩

include reg in
theorem weight_basis [Infinite K] (b : Module.Basis (Fin n) K V) :
    ∃ (b' : Module.Basis (Fin n) K V) (w : Fin n → Lattice r),
      ∀ i t, π (T.τ t) (b' i) = (character (w i) t : K) • b' i := by
  obtain ⟨b',w,hw,_⟩ := T.simultaneous_basis reg 1 (Subgroup.one_mem _) (fun x _ =>
    Submodule.subset_span ⟨1,by rw [map_one,one_apply_eq_self,one_smul]⟩) b
  exact ⟨b',w,hw⟩

theorem diagonal_of_eigen {c : G.Point K} (b : Module.Basis (Fin n) K V)
    (he : ∀ i, ∃ a : K, π c (b i) = a • b i) : ∃ z, π c = diagonal b z := by
  choose a ha using he
  have hn (i : Fin n) : a i ≠ 0 := fun h =>
    action_nonzero π (b.ne_zero i) c (by rw [ha,h,zero_smul])
  refine ⟨fun i => Units.mk0 (a i) (hn i),b.ext fun i => ?_⟩
  rw [diagonal_apply,ha]
  rfl

theorem diagonalize [IsAlgClosed K] [CharP K 2] (π : Action K (G.Point K) V)
    (b : Module.Basis (Fin n) K V) (reg : Flag.RegularCoefficients π) :
    ∃ k : ℕ, ∀ c ∈ Subgroup.centralizer (T.τ.range : Set (G.Point K)),
      ∃ b' : Module.Basis (Fin n) K V,
        (∀ g ∈ T.τ.range, ∃ z, π g = diagonal b' z) ∧
          ∃ z, π (c^(2^k : ℕ)) = diagonal b' z := by
  let : Module.Finite K V := Module.Finite.of_basis b
  let k := Module.finrank K V
  refine ⟨k,fun c hc => ?_⟩
  have hs : ⊤ ≤ Submodule.span K {v : V | ∃ a : K, π (c^(2^k : ℕ)) v = a • v} := by
    rw [map_pow]
    exact power_eigen_span (π c) k Nat.lt_two_pow_self.le
  obtain ⟨b',w,hw,he⟩ := T.simultaneous_basis reg _ (Subgroup.pow_mem _ hc _) hs b
  refine ⟨b',?_,diagonal_of_eigen b' he⟩
  rintro _ ⟨t,rfl⟩
  exact diagonal_of_eigen b' fun i => ⟨_,hw i t⟩

end
end CharTwo.AffineGroup.Torus
