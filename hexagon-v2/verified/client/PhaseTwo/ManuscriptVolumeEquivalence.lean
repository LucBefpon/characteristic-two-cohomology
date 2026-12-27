import PhaseTwo.ManuscriptVolumePolynomialTower

/-!
# Transport of a polynomial generator across a degree-preserving isomorphism
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

open CharTwo.Vertex CharTwo.Vertex.Injective CharTwo.Vertex.Free
open CharTwo.Extension2C.PoincareAlgebra
open MvPolynomial
variable {σ B R : Type} [CommRing B] [CommRing R] [Algebra K B] [Algebra K R] [Fintype σ]
    {m : ℕ} {H : ℤ → B → Prop} {L : ℤ → R → Prop} {r : σ → B}
    {β : Kˣ → B ≃ₐ[K] B} {α : Kˣ → R ≃ₐ[K] R}

theorem equivalence_dual (e : B ≃ₐ[K] R) :
    let _ := e.toAlgHom.toAlgebra
    ∃ f : R →ₗ[B] B, Perfect f ∧ ∀ a, f a = e.symm a := by
  let := e.toAlgHom.toAlgebra
  let f : R →ₗ[B] B :=
    { toFun := e.symm
      map_add' := map_add e.symm
      map_smul' := fun c a => by
        change e.symm (c • a) = c * e.symm a
        rw [Algebra.smul_def,map_mul]
        exact congrArg (fun t => t * e.symm a) (e.symm_apply_apply c) }
  refine ⟨f,?_,fun a => rfl⟩
  intro g
  refine ⟨e (g 1),?_,?_⟩
  · intro z
    obtain ⟨b,rfl⟩ := e.surjective z
    have he : e b = b • (1:R) := (mul_one _).symm
    change e.symm (e (g 1) * e b) = g (e b)
    rw [← map_mul,AlgEquiv.symm_apply_apply,he,map_smul,smul_eq_mul,mul_comm]
  intro z hz
  have he := hz 1
  rw [mul_one] at he
  exact e.symm.injective (he.trans (e.symm_apply_apply _).symm)

omit [Fintype σ] in
theorem Generator.map {n : ℤ} (hg : Generator β r n) (e : B ≃ₐ[K] R)
    (he : ∀ c : Kˣ, ∀ b, α c (e b) = e (β c b)) : Generator α (e ∘ r) n := by
  rw [← zero_add n]
  refine polynomial_tower e.toAlgHom he hg ?_
  obtain ⟨f,hf,hu⟩ := equivalence_dual e
  refine ⟨f,hf,fun c a => ?_⟩
  obtain ⟨b,rfl⟩ := e.surjective a
  rw [he,hu,hu,e.symm_apply_apply,e.symm_apply_apply,zpow_zero,Units.val_one,one_smul]

end
end PhaseTwo.ManuscriptVolume
