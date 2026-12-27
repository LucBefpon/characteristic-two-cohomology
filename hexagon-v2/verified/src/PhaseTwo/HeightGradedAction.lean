import PhaseTwo.HeightGradedTensor

/-! # A rational Rees action over any field -/

namespace PhaseTwo.HeightGraded
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {U : Increasing K R} {X : G.AlgebraAction R}

/-- The rational action on the Rees ring operates on each Laurent
coefficient by the original rational action. -/
def ReesInduced (U : Increasing K R) (X : G.AlgebraAction R)
    (Z : G.AlgebraAction U.rees) : Prop :=
  ∀ u : G.Dual, ∀ (z : U.rees) (m : ℤ),
    (Z.rep.action u z).val.coeff m = X.rep.action u (z.val.coeff m)

theorem rees_ext {x y : U.rees} (h : ∀ m, x.val.coeff m = y.val.coeff m) : x = y :=
  Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext h))

theorem rees_operator {ρ : U.rees →ₐ[K] U.rees ⊗[K] A} (h : Stable U X)
    (ho : ∀ (m : ℤ) (x : U.space m) (u : G.Dual),
      AlgebraAction.operator G ρ u (U.toIndexedAlgebra.incl m x) =
        U.toIndexedAlgebra.incl m ⟨_,h m x.val x.property u⟩)
    (u : G.Dual) (z : U.rees) (n : ℤ) :
    (AlgebraAction.operator G ρ u z).val.coeff n = X.rep.action u (z.val.coeff n) := by
  let p := (U.space n).subtype.comp (U.toIndexedAlgebra.component n)
  change p (AlgebraAction.operator G ρ u z) = X.rep.action u (p z)
  induction z using U.toIndexedAlgebra.induction with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | hom m x =>
    rw [ho]
    unfold p
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    by_cases hn : n = m
    · subst n
      rw [IndexedAlgebra.component_incl,IndexedAlgebra.component_incl]
      rfl
    rw [IndexedAlgebra.component_other _ hn,IndexedAlgebra.component_other _ hn,
      map_zero,map_zero]

theorem rees_exists (h : Stable U X) : ∃ Z : G.AlgebraAction U.rees, ReesInduced U X Z := by
  choose p hp using fun m => (U.toIndexedAlgebra.incl m).exists_extend
  have he (m : ℤ) (x : U.space m) : p m x.val = U.toIndexedAlgebra.incl m x :=
    LinearMap.congr_fun (hp m) x
  let t (m : ℤ) : U.space m →ₗ[K] U.rees ⊗[K] A :=
    (TensorProduct.map (p m) LinearMap.id).comp (X.ρ.toLinearMap.comp (U.space m).subtype)
  have h₁ : t 0 ⟨1,U.one⟩ = 1 := by
    change TensorProduct.map (p 0) LinearMap.id (X.ρ 1) = _
    rw [map_one]
    change TensorProduct.map (p 0) LinearMap.id ((1 : R) ⊗ₜ[K] (1 : A)) = _
    rw [TensorProduct.map_tmul,(show p 0 1 = 1 from
      (he 0 ⟨1,U.one⟩).trans U.toIndexedAlgebra.incl_unit)]
    rfl
  have hm (i j : ℤ) (x : U.space i) (y : U.space j) :
      t (i+j) ⟨x.val*y.val,U.mul x.property y.property⟩ = t i x * t j y := by
    refine tensor_mul h p ?_ i j x y
    intro a b c d
    rw [he a c,he b d,U.toIndexedAlgebra.incl_mul]
    exact he (a+b) ⟨_,U.mul c.property d.property⟩
  let ρ := U.toIndexedAlgebra.lift (C := U.rees ⊗[K] A) t h₁ hm
  have ho (m : ℤ) (x : U.space m) (u : G.Dual) :
      AlgebraAction.operator G ρ u (U.toIndexedAlgebra.incl m x) =
        U.toIndexedAlgebra.incl m ⟨_,h m x.val x.property u⟩ := by
    change Bar.FiniteGroup.slice u.lin (U.toIndexedAlgebra.lift (C := U.rees ⊗[K] A) t h₁ hm
      (U.toIndexedAlgebra.incl m x)) = _
    rw [IndexedAlgebra.lift_incl]
    change Bar.FiniteGroup.slice _ (TensorProduct.map (p m) LinearMap.id (X.ρ x.val)) = _
    rw [Bar.FiniteGroup.slice_map]
    exact he m ⟨_,h m x.val x.property u⟩
  have h₀ := rees_operator h ho
  refine ⟨AlgebraAction.ofOperator G ρ ?_ ?_,h₀⟩
  · intro z
    apply rees_ext
    intro m
    rw [h₀,map_one,one_apply_eq_self]
  intro u v z
  apply rees_ext
  intro m
  rw [h₀,h₀,h₀,map_mul]
  rfl

end
end PhaseTwo.HeightGraded
