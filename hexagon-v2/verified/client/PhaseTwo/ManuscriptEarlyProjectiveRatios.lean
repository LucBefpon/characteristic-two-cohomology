import CharTwo.GroupFunctorReductive
import CharTwo.SymbolPGLGeneralLinear

/-! # Projective matrix equations for PGL₄ in Example 11.5 -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

abbrev I := Fin 4
abbrev J := I × I
abbrev Space (R : Type) := Matrix J J R
abbrev Mat (R : Type) := Matrix I I R

/-- The entries have the form gᵢⱼ(g⁻¹)ₖₗ locally. These are the
rank-one flattening equations and the two matrix contractions. -/
structure Valid (a : Space R) : Prop where
  flat : ∀ i j k l p q r s, a (i,l) (j,k) * a (p,s) (q,r) = a (i,s) (j,r) * a (p,l) (q,k)
  left : ∀ i l, ∑ j, a (i,l) (j,j) = (1 : Mat R) i l
  right : ∀ j k, ∑ i, a (i,i) (j,k) = (1 : Mat R) k j

def swap (a : Space R) : Space R :=
  Matrix.of fun x y => a (y.2,y.1) (x.2,x.1)

omit [CommRing R] in
theorem swap_apply (a : Space R) (i j k l : I) : swap a (i,l) (j,k) = a (k,j) (l,i) := rfl

theorem one_pair (i j k l : I) :
    (1 : Space R) (i,l) (j,k) = (1 : Mat R) i j * (1 : Mat R) k l := by
  simp only [Matrix.one_apply,Prod.mk.injEq]
  by_cases hi : i = j <;> by_cases hl : k = l <;> simp [hi,hl,eq_comm (a := l) (b := k)]

namespace Valid
variable {a b : Space R}

theorem one : Valid (1 : Space R) where
  flat i j k l p q r s := by simp only [one_pair];ring
  left i l := by
    simp only [one_pair]
    rw [← Matrix.mul_apply,one_mul]
  right j k := by
    simp only [one_pair]
    simp [Matrix.one_apply]

theorem inverse (h : Valid a) : Valid (swap a) where
  flat i j k l p q r s := by
    simp only [swap_apply]
    exact (h.flat k l i j r s p q).trans (mul_comm _ _)
  left i l := by simp only [swap_apply];exact h.right l i
  right j k := by simp only [swap_apply];exact h.left k j

theorem cancel (h : Valid a) : a * swap a = 1 := by
  ext ⟨i,l⟩ ⟨j,k⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,one_pair]
  have e (x y : I) := h.flat i x y l k y x j
  simp only [swap_apply,e,← Finset.mul_sum,h.left,← Finset.sum_mul]

end Valid

end
end PhaseTwo.Manuscript.Projective
