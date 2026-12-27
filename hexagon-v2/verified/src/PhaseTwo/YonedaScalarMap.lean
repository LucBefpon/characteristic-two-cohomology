import PhaseTwo.YonedaScalarTensor

/-! # Extension and detection of arrows between modules -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 290000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra L B]
    {F : A →+* B} {X Y : Obj A} {X' Y' : Obj B} {n : ℕ}
attribute [local instance] scalars tower
variable {Z : Obj A} {Z' : Obj B}
    {i : X.V →ₛₗ[F] X'.V} {j : Y.V →ₛₗ[F] Y'.V}
    {k : Z.V →ₛₗ[F] Z'.V}

theorem scalar_tmul (e : L ⊗[K] X.V ≃ₗ[L] X'.V)
    (he : ∀ x, e ((1 : L) ⊗ₜ[K] x) = i x) (c : L) (x : X.V) :
    e (c ⊗ₜ[K] x) = c • i x := by
  rw [← he,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem effective_arrow (t : L ⊗[K] A ≃ₐ[L] B)
    (ht : ∀ a, t ((1 : L) ⊗ₜ[K] a) = F a)
    (hi : Extended K L F i) (f : X.V →ₗ[A] Y.V)
    (g : X'.V →ₗ[L] Y'.V) (hg : ∀ x, g (i x) = j (f x)) (b : B) (y : X'.V) :
    g (b • y) = b • g y := by
  obtain ⟨e,he⟩ := hi
  obtain ⟨z,rfl⟩ := t.surjective b
  induction z using TensorProduct.inductionOn with
  | add s r hs hr => rw [map_add,add_smul,map_add,hs,hr,add_smul]
  | tmul c a =>
    have tca : t (c ⊗ₜ[K] a) = c • F a := by
      rw [← ht,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [tca,smul_assoc,smul_assoc,map_smul]
    apply congrArg (c • ·)
    obtain ⟨z,rfl⟩ := e.surjective y
    induction z using TensorProduct.inductionOn with
    | add s r hs hr => rw [map_add,smul_add,map_add,hs,hr,map_add,smul_add]
    | tmul d x =>
      rw [scalar_tmul e he,smul_comm (F a) d,← map_smulₛₗ,map_smul,hg,map_smul,
        map_smulₛₗ,map_smul,hg,smul_comm (F a) d]

theorem extend_arrow (t : L ⊗[K] A ≃ₐ[L] B)
    (ht : ∀ a, t ((1 : L) ⊗ₜ[K] a) = F a)
    (hi : Extended K L F i) (hj : Extended K L F j) (f : X.V →ₗ[A] Y.V) :
    ∃ g : X'.V →ₗ[B] Y'.V, ∀ x, g (i x) = j (f x) := by
  obtain ⟨e,he⟩ := hi
  obtain ⟨d,hd⟩ := hj
  let g := d.toLinearMap.comp (((f.restrictScalars K).baseChange L).comp e.symm.toLinearMap)
  have hg (x : X.V) : g (i x) = j (f x) := by
    change d ((f.restrictScalars K).baseChange L (e.symm (i x))) = _
    rw [← he,e.symm_apply_apply,LinearMap.baseChange_tmul,hd]
    rfl
  exact ⟨⟨g.toAddHom, effective_arrow t ht ⟨e,he⟩ f g hg⟩,hg⟩

theorem tensor_square (e : L ⊗[K] X.V ≃ₗ[L] X'.V)
    (he : ∀ x, e ((1 : L) ⊗ₜ[K] x) = i x)
    (d : L ⊗[K] Y.V ≃ₗ[L] Y'.V) (hd : ∀ y, d ((1 : L) ⊗ₜ[K] y) = j y)
    {f : X.V →ₗ[A] Y.V} {g : X'.V →ₗ[B] Y'.V} (hg : ∀ x, g (i x) = j (f x))
    (z : L ⊗[K] X.V) : g (e z) = d (((f.restrictScalars K).lTensor L) z) := by
  induction z using TensorProduct.inductionOn with
  | add s r hs hr => simp only [map_add,hs,hr]
  | tmul c x =>
    rw [LinearMap.lTensor_tmul,scalar_tmul e he,scalar_tmul d hd,
      LinearMap.map_smul_of_tower,hg]
    rfl

end
end PhaseTwo.YonedaScalar
