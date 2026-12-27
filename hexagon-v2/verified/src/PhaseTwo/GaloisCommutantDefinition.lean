import PhaseTwo.GaloisBlockIndex

/-! # Compatible coefficients on Galois-permuted summands -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

/-- The geometric scalar criterion for a subalgebra of ground endomorphisms. -/
def Commutant (C : Subalgebra K (Module.End K R)) : Prop :=
  ∀ T : Module.End K R, T ∈ C ↔
    ∃ c : I → E, ∀ i, (s.pr i).comp (T.baseChange E) = c i • s.pr i

/-- Arbitrary coefficient families, subject only to Galois compatibility. -/
def coefficients : Subalgebra K (I → E) where
  carrier := {c | ∀ σ : E ≃ₐ[K] E, ∀ i, c (s.move σ i) = σ (c i)}
  zero_mem' _ _ := (map_zero _).symm
  one_mem' _ _ := (map_one _).symm
  add_mem' {x y} hx hy σ i := by
    rw [Pi.add_apply,Pi.add_apply,hx,hy,map_add]
  mul_mem' {x y} hx hy σ i := by
    rw [Pi.mul_apply,Pi.mul_apply,hx,hy,map_mul]
  algebraMap_mem' a σ _ := (σ.commutes a).symm

theorem coefficients_iff (c : I → E) :
    c ∈ s.coefficients ↔ ∀ σ : E ≃ₐ[K] E, ∀ i, c (s.move σ i) = σ (c i) := Iff.rfl

theorem conjugate_base (T : Module.End K R) (σ : E ≃ₐ[K] E) :
    conjugate σ (T.baseChange E) = T.baseChange E := by
  rw [conjugate_eq_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a x => rw [LinearMap.baseChange_tmul,permute_tmul,permute_tmul,LinearMap.baseChange_tmul]

theorem compatibility {T : Module.End K R} {c : I → E}
    (h : ∀ i, (s.pr i).comp (T.baseChange E) = c i • s.pr i) : c ∈ s.coefficients := by
  intro σ i
  have he := congrArg (conjugate σ) (h i)
  rw [conjugate_comp,conjugate_smul,s.conjugate_pr,conjugate_base,h] at he
  exact smul_left_injective E (s.nonzero _) he

end
end PhaseTwo.GaloisBlock.System
