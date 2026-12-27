import PhaseTwo.Defect

/-!
# A projected defect criterion for descending algebra isomorphisms

A linear projection P on the target is allowed to be arbitrary, provided
that it commutes with taking the chosen component of the coefficients.
If products of two errors die under P, the projected Leibniz identity
holds everywhere.
-/
namespace PhaseTwo.Ground
open CharTwo CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B C D : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [CommRing C] [Algebra K C] [CommRing D] [Algebra L D]
    {i : A →+* B} {j : C →+* D}
    (hi : Scalar.Extends K L i) (hj : Scalar.Extends K L j)
    (u : L →ₗ[K] K) (hu : u 1 = 1) (φ : B ≃ₐ[L] D)

def error : B →ₗ[L] D := φ.toLinearMap.comp (difference hi hj u φ)

theorem error_apply (x : B) : error hi hj u φ x = φ x - average hi hj u φ x :=
  difference_apply hi hj u φ x

variable (P : D →ₗ[L] D) (hp : ∀ z, P (j (hj.part u z)) = j (hj.part u (P z)))

include hu hp in
theorem error_rational (h : ∀ a, ∃ c, P (φ (i a)) = j c) :
    ∀ b, P (error hi hj u φ b) = 0 := by
  intro b
  obtain ⟨S,he⟩ := hi.expand b
  rw [← he,map_sum,map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  obtain ⟨c,hc⟩ := h (hi.part ((Scalar.basis K L).coord t) b)
  rw [map_smul,map_smul,error_apply,average_base,map_sub,hp,hc,hj.part_apply,
    hu,one_smul,sub_self,smul_zero]

include hu hp in
theorem error_product (h : ∀ x y, P (error hi hj u φ x * error hi hj u φ y) = 0)
    (x y : B) : P (error hi hj u φ (x*y)) =
      P (error hi hj u φ x * φ y) + P (φ x * error hi hj u φ y) := by
  let f := difference hi hj u φ
  have hker : leibnizError f x y ∈ LinearMap.ker (P.comp φ.toLinearMap) := by
    refine error_span _ _ ?_ (hi.spans x) (hi.spans y)
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    change P (φ (leibnizError (difference hi hj u φ) (i a) (i b))) = 0
    rw [error_formula hi hj u hu,map_neg,map_add,hp]
    change -(P (error hi hj u φ (i a) * error hi hj u φ (i b)) +
      j (hj.part u (P (error hi hj u φ (i a) * error hi hj u φ (i b))))) = 0
    rw [h,map_zero,map_zero,add_zero,neg_zero]
  change P (φ (f (x*y) - (f x * y + x * f y))) = 0 at hker
  rw [map_sub,map_add,map_mul φ,map_mul φ,map_sub,map_add,sub_eq_zero] at hker
  exact hker

theorem error_descend (h : ∀ b, error hi hj u φ b = 0) :
    ∃ ψ : A ≃ₐ[K] C, ∀ a, j (ψ a) = φ (i a) := by
  apply hi.descend hj
  apply image_of_difference_zero hi hj u φ
  intro b
  exact φ.injective ((h b).trans (map_zero φ).symm)

section Action

variable {R : Type} [CommRing R] [Algebra K R] {G : AffineGroup K R}
    (X : G.AlgebraAction A) (Y : (G.extendField L).AlgebraAction B)
    (U : G.AlgebraAction C) (V : (G.extendField L).AlgebraAction D)
    (hXY : ∀ u v x, hi.part u (Y.rep.action v (i x)) = X.rep.action (G.lowerDual L u v) x)
    (hUV : ∀ u v x, hj.part u (V.rep.action v (j x)) = U.rep.action (G.lowerDual L u v) x)

include hXY hUV in
theorem error_act (hφ : Y.Equivariant V φ.toAlgHom) (g : (G.extendField L).Point L)
    (b : B) : error hi hj u φ (Y.act g b) = V.act g (error hi hj u φ b) := by
  rw [error_apply,error_apply,map_sub]
  refine congrArg₂ (· - ·) (AlgebraAction.Equivariant.on_act hφ g b).symm ?_
  rw [Y.act_apply,V.act_apply]
  exact (average_action hi hj X Y U V hXY hUV u φ
    (fun v a => AlgebraAction.Equivariant.on_rep hφ v a) _ _).symm

include hXY hUV in
theorem descend_equivariant (hφ : Y.Equivariant V φ.toAlgHom)
    {ψ : A ≃ₐ[K] C} (he : ∀ a, j (ψ a) = φ (i a)) : X.Equivariant U ψ.toAlgHom := by
  apply AlgebraAction.equivariant_action.mpr
  intro w x
  apply hj.injective
  change j (U.rep.action w (ψ x)) = j (ψ (X.rep.action w x))
  rw [← action_raise hj U V hUV,he,he,← action_raise hi X Y hXY]
  exact AlgebraAction.Equivariant.on_rep hφ _ _

end Action

end
end PhaseTwo.Ground
