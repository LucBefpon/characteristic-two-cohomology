import CharTwo.ActionLaws

/-! # Rational actions inherited by stable subalgebras and quotients -/
namespace CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
open Algebra.TensorProduct
open Bar.FiniteGroup
noncomputable section
set_option autoImplicit false
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] {G : AffineGroup K A}

def tensorMap (A : Type) [CommRing A] [Algebra K A] (f : B →ₐ[K] C) :
    B ⊗[K] A →ₐ[K] C ⊗[K] A := Algebra.TensorProduct.map f (AlgHom.id K A)

theorem slice_tensorMap (u : A →ₗ[K] K) (f : B →ₐ[K] C) (t : B ⊗[K] A) :
    Bar.FiniteGroup.slice u (tensorMap A f t) = f (Bar.FiniteGroup.slice u t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul b a =>
    rw [tensorMap, Algebra.TensorProduct.map_tmul, Bar.FiniteGroup.slice_simple,
      Bar.FiniteGroup.slice_simple, map_smul]
    rfl

theorem tensorMap_inj (A : Type) [CommRing A] [Algebra K A]
    (f : B →ₐ[K] C) (hf : Function.Injective f) : Function.Injective (tensorMap A f) := by
  intro x y h
  apply slice_ext_right
  intro u
  apply hf
  rw [← slice_tensorMap, ← slice_tensorMap, h]

theorem tensorMap_mem (f : B →ₐ[K] C) (hf : Function.Injective f) (t : C ⊗[K] A)
    (h : ∀ u : A →ₗ[K] K, Bar.FiniteGroup.slice u t ∈ f.range) : t ∈ (tensorMap A f).range := by
  obtain ⟨r, hr⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  rw [AlgHom.mem_range]
  refine ⟨TensorProduct.map r LinearMap.id t, ?_⟩
  apply slice_ext_right
  intro u
  rw [slice_tensorMap, Bar.FiniteGroup.slice_map]
  obtain ⟨b, hb⟩ := (AlgHom.mem_range f).mp (h u)
  rw [← hb]
  exact congrArg f (LinearMap.congr_fun hr b)

theorem equivariant_action {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C} :
    X.Equivariant Y f ↔ ∀ u : G.Dual, ∀ b, Y.rep.action u (f b) = f (X.rep.action u b) := by
  refine ⟨fun h => Equivariant.on_rep h, fun h => equivariant_iff.mpr ?_⟩
  intro b
  apply slice_ext_right
  intro u
  change _ = Bar.FiniteGroup.slice u (tensorMap A f (X.ρ b))
  rw [slice_tensorMap]
  exact h (Dual.ofLin G u) b

set_option maxHeartbeats 700000 in
/-- An invariant image inherits a rational action. -/
theorem exists_of_injective (Y : G.AlgebraAction C) (f : B →ₐ[K] C) (hf : Function.Injective f)
    (h : ∀ u : G.Dual, ∀ b, Y.rep.action u (f b) ∈ f.range) :
    ∃ X : G.AlgebraAction B, X.Equivariant Y f := by
  let i := tensorMap A f
  let e := AlgEquiv.ofInjective i (tensorMap_inj A f hf)
  have hm (b : B) : Y.ρ (f b) ∈ i.range :=
    tensorMap_mem f hf _ (fun u => h (Dual.ofLin G u) b)
  let ρ := e.symm.toAlgHom.comp ((Y.ρ.comp f).codRestrict _ hm)
  have he (b : B) : i (ρ b) = Y.ρ (f b) :=
    congrArg Subtype.val (e.apply_symm_apply (((Y.ρ.comp f).codRestrict _ hm) b))
  have ho (u : G.Dual) (b : B) :
      Y.rep.action u (f b) = f (operator G ρ u b) := by
    change Bar.FiniteGroup.slice u.lin (Y.ρ (f b)) = _
    rw [← he]
    exact slice_tensorMap _ _ _
  have h₁ (b : B) : operator G ρ 1 b = b := by
    apply hf
    rw [← ho, map_one, one_apply_eq_self]
  have h₂ (u v : G.Dual) (b : B) :
      operator G ρ (u*v) b = operator G ρ u (operator G ρ v b) := by
    apply hf
    rw [← ho, ← ho, ← ho, map_mul, mul_apply_eq_comp]
  refine ⟨ofOperator G ρ h₁ h₂, equivariant_action.mpr ?_⟩
  exact ho

set_option maxHeartbeats 700000 in
/-- A stable kernel determines the quotient action. -/
theorem exists_of_surjective (X : G.AlgebraAction B) (f : B →ₐ[K] C) (hf : Function.Surjective f)
    (h : ∀ u : G.Dual, ∀ b, f b = 0 → f (X.rep.action u b) = 0) :
    ∃ Y : G.AlgebraAction C, X.Equivariant Y f := by
  let p := (tensorMap A f).comp X.ρ
  have ker (b : B) (hb : b ∈ RingHom.ker f) : p b = 0 := by
    apply slice_ext_right
    intro u
    rw [map_zero]
    change Bar.FiniteGroup.slice u (tensorMap A f (X.ρ b)) = 0
    rw [slice_tensorMap]
    exact h (Dual.ofLin G u) b hb
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  let ρ := (Ideal.Quotient.liftₐ _ p ker).comp e.symm.toAlgHom
  have he (b : B) : ρ (f b) = p b := by
    change Ideal.Quotient.liftₐ _ p ker (e.symm (f b)) = _
    rw [show e.symm (f b) = Ideal.Quotient.mk _ b from
      Ideal.quotientKerAlgEquivOfSurjective_symm_apply _ _]
    rfl
  have ho (u : G.Dual) (b : B) :
      operator G ρ u (f b) = f (X.rep.action u b) := by
    change Bar.FiniteGroup.slice u.lin (ρ (f b)) = _
    rw [he]
    exact slice_tensorMap _ _ _
  have h₁ (c : C) : operator G ρ 1 c = c := by
    obtain ⟨b, rfl⟩ := hf c
    rw [ho, map_one, one_apply_eq_self]
  have h₂ (u v : G.Dual) (c : C) :
      operator G ρ (u*v) c = operator G ρ u (operator G ρ v c) := by
    obtain ⟨b, rfl⟩ := hf c
    rw [ho, ho, ho, map_mul, mul_apply_eq_comp]
  refine ⟨ofOperator G ρ h₁ h₂, equivariant_action.mpr ?_⟩
  exact ho

end
end CharTwo.AffineGroup.AlgebraAction
