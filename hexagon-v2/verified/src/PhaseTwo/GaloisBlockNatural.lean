import PhaseTwo.GaloisBlockDirect

/-! # Comparing two decompositions under a common choice of coordinates -/
namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
variable {S : Type} [CommRing S] [Algebra K S] (s : System K E R I) (t : System K E S I)
    (f : R ≃ₐ[K] S)

def extend (E : Type) [Field E] [Algebra K E] (f : R ≃ₐ[K] S) :
    E ⊗[K] R ≃ₐ[E] E ⊗[K] S :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) f

theorem extend_tmul (c : E) (x : R) : extend E f (c ⊗ₜ[K] x) = c ⊗ₜ[K] f x := rfl

theorem extend_permute (σ : E ≃ₐ[K] E) (x : E ⊗[K] R) :
    extend E f (permute σ x) = permute σ (extend E f x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul c x => rw [permute_tmul,extend_tmul,extend_tmul,permute_tmul]

def Preserves : Prop :=
  ∀ i x, extend E f (s.pr i x) = t.pr i (extend E f x)

variable {s t f} (h : Preserves s t f)
include h

theorem Preserves.move (σ : E ≃ₐ[K] E) (i : I) : s.move σ i = t.move σ i := by
  apply t.pr_injective
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (extend E f).surjective x
  rw [← h,← s.conjugate_pr,← t.conjugate_pr,conjugate_formula,conjugate_formula,
    extend_permute,h,extend_permute]

variable [FiniteDimensional K E]

theorem Preserves.orbit (i : I) : s.orbit i = t.orbit i := by
  ext j
  rw [s.mem_orbit,t.mem_orbit]
  simp only [h.move]

theorem Preserves.block (i : I) (x : E ⊗[K] R) :
    extend E f (s.block i x) = t.block i (extend E f x) := by
  rw [System.block,System.block,LinearMap.sum_apply,map_sum,LinearMap.sum_apply,h.orbit]
  exact Finset.sum_congr rfl fun j _ => h j x

variable [IsGalois K E]

theorem Preserves.ground (i : I) (x : R) :
    f (s.ground i x) = t.ground i (f x) := by
  apply GaloisProjection.one_injective E (K := K)
  have he := h.block i ((1:E) ⊗ₜ[K] x)
  rw [s.ground_tmul,extend_tmul,extend_tmul,t.ground_tmul] at he
  exact he

end
end PhaseTwo.GaloisBlock
