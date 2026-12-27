import PhaseTwo.GaloisBlockLabel
import PhaseTwo.GaloisBlockMove

/-! # Galois permutations preserve the monoid law and all ground-field grades -/

noncomputable section
namespace PhaseTwo.GaloisBlock.System
open CharTwo CharTwo.AffineGroup PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 460000

variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

theorem move_pr (σ : E ≃ₐ[K] E) (i : I) (x : E ⊗[K] R) :
    s.pr (s.move σ i) (permute σ x) = permute σ (s.pr i x) := by
  rw [← s.conjugate_pr,conjugate_permute]

variable {s}

theorem Grade.move_grade {δ : Type} {D : δ → Submodule K R} {deg : I → δ}
    (h : s.Grade D deg) (σ : E ≃ₐ[K] E) (i : I) :
    deg (s.move σ i) = deg i := by
  by_contra he
  obtain ⟨x,hx⟩ := s.label_exists i
  have ht := h.away _ _ _ (permute_mem σ _ (h.layer i x)) he
  rw [s.move_pr,show s.pr i (s.pr i x) = s.pr i x from LinearMap.congr_fun (s.idem i) x] at ht
  exact permute_ne_zero σ hx ht

theorem Multiplicative.move_add [Add I] (h : s.Multiplicative) (σ : E ≃ₐ[K] E) (i j : I) :
    s.move σ (i+j) = s.move σ i + s.move σ j := by
  obtain ⟨x,y,hz⟩ := h.nonzero i j
  apply s.label_unique (permute_ne_zero σ hz)
  · rw [s.move_pr,h.product]
  rw [map_mul,← s.move_pr,← s.move_pr,h.product]

def Multiplicative.addPermutation [Add I] (h : s.Multiplicative) (σ : E ≃ₐ[K] E) :
    I ≃+ I where
  toEquiv := s.permutation σ
  map_add' := h.move_add σ

theorem Multiplicative.move_zero [AddCancelMonoid I] (h : s.Multiplicative)
    (σ : E ≃ₐ[K] E) : s.move σ 0 = 0 := by
  apply add_left_cancel (a := s.move σ 0)
  rw [← h.move_add,add_zero,add_zero]

end PhaseTwo.GaloisBlock.System
