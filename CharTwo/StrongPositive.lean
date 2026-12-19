import CharTwo.VertexFOperator
import CharTwo.Cartier

/-!
# Splittings with a strictly positive Frobenius exponent

The auxiliary splitting predicate allows exponent zero. In a domain
which is not a field a nonzero nonunit rules that case out. A field,
even an imperfect one, has an exponent-one retraction from a basis
over its squares.
-/
namespace CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {R : Type} [CommRing R]

theorem field_one (L : Type) [Field L] [CharP L 2] :
    ∃ f : L →+ L, FLinear 1 f ∧ f 1 = 1 := by
  let b := Cartier.field L
  obtain ⟨i,hi⟩ : ∃ i, b.part i 1 ≠ 0 := by
    by_contra! h
    obtain ⟨s,hs⟩ := b.recover 1
    have he := hs s (Finset.Subset.refl s)
    simp only [h,zero_pow (by decide : 2 ≠ 0),zero_mul,Finset.sum_const_zero] at he
    exact zero_ne_one he
  have hf : FLinear 1 (b.part i) := by
    intro x y
    rw [pow_one]
    exact b.project i x y
  let a := (b.part i 1)⁻¹
  exact ⟨_,hf.scale (a^2),by
    change b.part i (1*a^2) = 1
    rw [mul_comm,b.project]
    exact inv_mul_cancel₀ hi⟩

variable [CharP R 2] [IsDomain R]

theorem Strong.positive_one (h : Strong R) :
    ∃ (e : ℕ) (f : R →+ R), 0 < e ∧ FLinear e f ∧ f 1 = 1 := by
  by_cases hfield : IsField R
  · have hh := @field_one R hfield.toField inferInstance
    obtain ⟨f,hf,h1⟩ := hh
    exact ⟨1,f,by decide,hf,h1⟩
  have hn : ∃ x : R, x ≠ 0 ∧ ¬ IsUnit x := by
    by_contra! hu
    exact hfield ⟨exists_pair_ne R,mul_comm,fun ha => (hu _ ha).exists_right_inv⟩
  obtain ⟨x,hx,hu⟩ := hn
  obtain ⟨e,f,hf,h1⟩ := h x hx
  have hp : 0 < e := by
    by_contra! he
    have hb := hf x 1
    rw [Nat.eq_zero_of_le_zero he,pow_zero,pow_one,mul_one,h1] at hb
    exact hu (isUnit_iff_exists_inv.mpr ⟨f 1,hb.symm⟩)
  exact ⟨e,_,hp,hf.scale x,by change f (1*x) = 1; rwa [one_mul]⟩

theorem Strong.positive (h : Strong R) (x : R) (hx : x ≠ 0) :
    ∃ (e : ℕ) (f : R →+ R), 0 < e ∧ FLinear e f ∧ f x = 1 := by
  obtain ⟨d,g,hd,hg,h1⟩ := h.positive_one
  obtain ⟨e,f,hf,he⟩ := h x hx
  exact ⟨d+e,_,by omega,hg.comp hf,(congrArg g he).trans h1⟩

end
end CharTwo.Vertex.FRegular
