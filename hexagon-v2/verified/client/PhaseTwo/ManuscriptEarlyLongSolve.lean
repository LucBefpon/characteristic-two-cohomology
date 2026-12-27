import CharTwo.SymbolOrbitRanksKernel
import CharTwo.SymbolIntegralRank

/-! # The toral linear system in the cascade lift -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.OrbitLattice
set_option autoImplicit false

theorem factor {k U V W : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : U →ₗ[k] V) (g : U →ₗ[k] W) (h : f.ker ≤ g.ker) :
    ∃ p : V →ₗ[k] W, ∀ u, p (f u) = g u := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  obtain ⟨p, hp⟩ := (g.comp s).exists_extend
  refine ⟨p,fun u => ?_⟩
  have hu := LinearMap.congr_fun hs (f.rangeRestrict u)
  have hz : s (f.rangeRestrict u) - u ∈ f.ker :=
    LinearMap.mem_ker.mpr (by rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val hu)
  have hv := LinearMap.mem_ker.mp (h hz)
  rw [map_sub,sub_eq_zero] at hv
  exact (LinearMap.congr_fun hp (f.rangeRestrict u)).trans hv

/-- A vector is obtained by evaluating the rows of the transposed
matrix on a torus tangent vector if it annihilates every integral
relation modulo two. -/
theorem solve {K I : Type} [Field K] [CharP K 2] [Fintype I] {n : ℕ}
    (R : Matrix (Fin n) I ℤ) (c : I → K)
    (h : ∀ (u : I → ℤ) (z : Fin n → ℤ), R.mulVecLin u = z + z →
      ∑ i, (u i : K) * c i = 0) :
    ∃ x : Fin n → K, ∀ i, ∑ j, (R j i : K) * x j = c i := by
  classical
  let : Algebra (ZMod 2) K := (ZMod.castHom (dvd_refl 2) K).toAlgebra
  let f := (R.map (Int.castRingHom (ZMod 2))).mulVecLin
  let g := Fintype.linearCombination (ZMod 2) c
  have hk : f.ker ≤ g.ker := by
    intro v hv
    obtain ⟨u,rfl⟩ := reduce_surjective v
    change reduce u ∈ (R.map (Int.castRingHom (ZMod 2))).mulVecLin.ker at hv
    rw [LinearMap.mem_ker,reduce_mulVec,reduce_zero] at hv
    obtain ⟨z,hz⟩ := hv
    rw [LinearMap.mem_ker]
    change Fintype.linearCombination (ZMod 2) c (reduce u) = 0
    simpa only [Fintype.linearCombination_apply,reduce,Algebra.smul_def,map_intCast] using h u z hz
  obtain ⟨p,hp⟩ := factor f g hk
  refine ⟨fun j => p (Pi.single j 1), fun i => ?_⟩
  have hf : f (Pi.single i 1) = fun j => (R j i : ZMod 2) := by
    funext j
    simp [f, Matrix.mulVec_single]
  have hg : g (Pi.single i 1) = c i := by
    rw [show g = Fintype.linearCombination (ZMod 2) c from rfl,
      Fintype.linearCombination_apply,Finset.sum_eq_single i]
    · rw [Pi.single_eq_same,one_smul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,zero_smul]
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  have hm := hp (Pi.single i 1)
  rw [hg,← (Pi.basisFun (ZMod 2) (Fin n)).sum_repr (f _),map_sum] at hm
  simp only [Pi.basisFun_repr,hf,map_smul,Pi.basisFun_apply] at hm
  simpa only [Algebra.smul_def,map_intCast] using hm

end
end PhaseTwo.Manuscript.Long
