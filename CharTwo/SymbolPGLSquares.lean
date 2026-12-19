import CharTwo.SymbolPGLNatural

/-!
# On the simply connected cone the same subalgebra is exactly the squares

Pulling the invariants of the adjoint form back to the SL₂ nullcone
gives the subalgebra generated over K by squares, even for imperfect K.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

abbrev back : P K →ₐ[K] (S K).Cone := (projection K).pullN.comp (fromPlane K)

theorem back_U : back K (U K) = (S K).polyD.restrict (SL2.u K) := pullN_U K
theorem back_V : back K (V K) = (S K).polyD.restrict (SL2.v K) := pullN_V K
theorem back_UV : back K (U K * V K) = (S K).polyD.restrict (SL2.h K)^2 := by
  rw [map_mul,back_U,back_V,SL2.square_on_cone]

theorem back_le_squares : E K ≤ (squares K (S K).Cone).comap (back K) := by
  apply Algebra.adjoin_le
  rintro y (rfl|rfl|h)
  · rw [SetLike.mem_coe,Subalgebra.mem_comap,map_pow]
    exact sq_mem K _
  · rw [SetLike.mem_coe,Subalgebra.mem_comap,back_UV]
    exact sq_mem K _
  rw [Set.mem_singleton_iff.mp h,SetLike.mem_coe,Subalgebra.mem_comap,map_pow]
  exact sq_mem K _

theorem squares_le_back : squares K (S K).Cone ≤ (E K).map (back K) := by
  let H := (E K).map (back K)
  let f := (S K).polyD.restrict.comp (SL2.tangentMap K)
  have hv (i : Fin 3) : f (X i)^2 ∈ H := by
    fin_cases i
    · refine ⟨_,UV K,?_⟩
      exact (back_UV K).trans (congrArg (fun z => (S K).polyD.restrict z ^ 2)
        (SL2.tangentMap_h K).symm)
    · refine ⟨_,UU K,?_⟩
      change back K (U K ^ 2) = _
      rw [map_pow,back_U]
      exact congrArg (fun z => (S K).polyD.restrict z ^ 2) (SL2.tangentMap_u K).symm
    · refine ⟨_,VV K,?_⟩
      change back K (V K ^ 2) = _
      rw [map_pow,back_V]
      exact congrArg (fun z => (S K).polyD.restrict z ^ 2) (SL2.tangentMap_v K).symm
  apply Algebra.adjoin_le
  rintro _ ⟨z,rfl⟩
  obtain ⟨x,rfl⟩ := (S K).polyD.restrict_surjective z
  obtain ⟨p,rfl⟩ := (SL2.cotangent K).surjective x
  change (f p)^2 ∈ H
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [C_eq_algebraMap,AlgHom.commutes]
    exact H.pow_mem (H.algebraMap_mem r) _
  | add p q hp hq => rw [map_add,AffineGroup.add_sq K];exact H.add_mem hp hq
  | mul_X p i hp => rw [map_mul,mul_pow];exact H.mul_mem hp (hv i)

theorem squares_on_SL : (invariants K).map (projection K).pullN = squares K (S K).Cone := by
  have he : (invariants K).map (projection K).pullN = (E K).map (back K) := by
    rw [←invariants_image]
    apply le_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨_,⟨z,hz,rfl⟩,?_⟩
      exact congrArg (projection K).pullN ((plane K).symm_apply_apply z)
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,congrArg (projection K).pullN ((plane K).symm_apply_apply z).symm⟩
  rw [he]
  exact le_antisymm (Subalgebra.map_le.mpr (back_le_squares K)) (squares_le_back K)

end
end CharTwo.PGL2
