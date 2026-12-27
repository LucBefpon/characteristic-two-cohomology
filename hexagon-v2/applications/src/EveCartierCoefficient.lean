import EveCartierField

/-!
# Cartier on the coefficient of a coordinate top form

This construction takes only a field, its square-subfield degree and
dual coordinates. It does not use a splitting or an invariant generator.
First show that the released top coefficient belongs to the square
subfield on the full squarefree basis, then invert Frobenius there.
-/
noncomputable section
namespace EveCartier
open PhaseTwo.ManuscriptVolume CharTwo CharTwo.Vertex.FRegular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {E : Type} [Field E] [CharP E 2] {n : ℕ}
    {x : Fin n → E} {δ : Fin n → E →ₗ[squares E] E}
    (hd : Module.finrank (squares E) E = 2 ^ n) (hδ : Dual x δ)

include hd hδ in
theorem top_square (z : E) : ∃ a : E, a^2 = top δ z := by
  have hz : z ∈ Submodule.span (squares E) (Set.range (mono x)) := by
    rw [hδ.span (by rw [Fintype.card_fin]; exact hd)]
    exact Submodule.mem_top
  suffices top δ z ∈ squares E from RingHom.mem_fieldRange.mp this
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨I,rfl⟩ := h
    rw [hδ.top_mono]
    split
    · exact (squares E).one_mem
    · exact (squares E).zero_mem
  | zero => rw [map_zero]; exact (squares E).zero_mem
  | add _ _ _ _ h k => rw [map_add]; exact (squares E).add_mem h k
  | smul a _ _ h =>
    rw [map_smul,Algebra.smul_def]
    exact (squares E).mul_mem a.property h

/-- The coefficient of Cartier(y dx) relative to dx. -/
def coordinateCartier : E →+ E :=
  AddMonoidHom.mk' (fun y => (top_square hd hδ y).choose) fun y z => by
    apply frobenius_inj E 2
    rw [frobenius_def,frobenius_def,AffineGroup.add_sq E,(top_square hd hδ _).choose_spec,
      (top_square hd hδ _).choose_spec,(top_square hd hδ _).choose_spec,map_add]

theorem coordinate_square (y : E) : (coordinateCartier hd hδ y)^2 = top δ y :=
  (top_square hd hδ y).choose_spec

theorem coordinate_linear : FLinear 1 (coordinateCartier hd hδ) := by
  intro y z
  change coordinateCartier hd hδ (y^2*z) = y * coordinateCartier hd hδ z
  apply frobenius_inj E 2
  rw [frobenius_def,frobenius_def,coordinate_square,mul_pow,coordinate_square]
  exact map_smul (top δ) (⟨y^2,⟨y,rfl⟩⟩ : squares E) z

/-- Parity rule including arbitrary coefficients in the square subfield. -/
theorem coordinate_mono (y : E) (I : Finset (Fin n)) :
    coordinateCartier hd hδ (y^2 * mono x I) = if I = Finset.univ then y else 0 := by
  rw [(coordinate_linear hd hδ).square]
  apply frobenius_inj E 2
  rw [frobenius_def,frobenius_def,mul_pow,coordinate_square,hδ.top_mono]
  split <;> simp

#print axioms top_square
#print axioms coordinate_square
#print axioms coordinate_linear
#print axioms coordinate_mono
end EveCartier
end
