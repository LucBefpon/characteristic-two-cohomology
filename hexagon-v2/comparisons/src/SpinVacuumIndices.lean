import SpinCliffordMatrix

/-!
# Summing a spinor row supported in degrees zero, one and two
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {R : Type} [CommRing R]

namespace Vacuum

abbrev Idx (n : ℕ) := (Unit ⊕ Fin n) ⊕ {p : Fin n × Fin n // p.1 < p.2}

def base (n : ℕ) : Bits n := fun _ => false
def single (i : Fin n) := flip i (base n)
def pair (i j : Fin n) := flip j (single i)

def content : Idx n → Bits n
  | .inl (.inl _) => base n
  | .inl (.inr i) => single i
  | .inr p => pair p.val.1 p.val.2

theorem single_true (i j : Fin n) : single i j = true ↔ j = i := by
  by_cases h : j = i <;> simp [single,flip,base,h]

theorem pair_true {i j : Fin n} (h : i < j) (k : Fin n) :
    pair i j k = true ↔ k = i ∨ k = j := by
  by_cases e : k = j
  · subst k
    simp [pair,single,flip_away h.ne.symm,base]
  rw [pair,flip_away e,single_true,or_iff_left e]

theorem unique : Function.Injective (content (n := n)) := by
  intro a b he
  have h (i : Fin n) : content a i = true ↔ content b i = true := by rw [he]
  rcases a with (⟨⟩|i)|⟨⟨i,j⟩,hij⟩ <;> rcases b with (⟨⟩|k)|⟨⟨k,l⟩,hkl⟩
  · rfl
  · simpa [content,base,single_true] using h k
  · simpa [content,base,pair_true (show k < l from hkl)] using h k
  · simpa [content,base,single_true] using h i
  · have hx := h i
    simp only [content,single_true,true_iff] at hx
    rw [hx]
  · have hk := h k
    have hl := h l
    simp [content,single_true,pair_true (show k < l from hkl)] at hk hl
    change k < l at hkl
    omega
  · simpa [content,base,pair_true (show i < j from hij)] using h i
  · have hi := h i
    have hj := h j
    simp [content,single_true,pair_true (show i < j from hij)] at hi hj
    change i < j at hij
    omega
  · change i < j at hij
    change k < l at hkl
    have hi := h i
    have hj := h j
    simp [content,pair_true hij,pair_true hkl] at hi hj
    have hk : i = k := by omega
    have hl : j = l := by omega
    subst k l
    rfl

theorem sum_rows (g : Bits n → R) (hg : ∀ y ∉ Set.range content, g y = 0) :
    ∑ y, g y = g (base n) + (∑ i, g (single i)) +
      ∑ i : Fin n, ∑ j : Fin n, if i < j then g (pair i j) else 0 := by
  let u := fun p : Fin n × Fin n => if p.1 < p.2 then g (pair p.1 p.2) else (0:R)
  have he : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, g (content (.inr p))) = ∑ p, u p := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro p hp
      exact ite_eq_right (fun h => hp ⟨⟨p,h⟩,rfl⟩)
    exact fun p => (ite_eq_left p.property).symm
  rw [← Fintype.sum_of_injective content unique (fun i => g (content i)) g hg (fun _ => rfl),
    Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique,he,Fintype.sum_prod_type]
  rfl

theorem range_pair (i j : Fin n) : flip j (single i) ∈ Set.range content := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact ⟨.inr ⟨(i,j),h⟩,rfl⟩
  · exact ⟨.inl (.inl ()),(flip_flip _ _).symm⟩
  exact ⟨.inr ⟨(j,i),h⟩,flip_comm h.ne.symm _⟩

end Vacuum

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
