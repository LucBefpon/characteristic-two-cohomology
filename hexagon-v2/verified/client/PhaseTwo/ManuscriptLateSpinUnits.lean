import PhaseTwo.ManuscriptLateSpinDiagonal

/-! # Corollaries 12.4 and 12.5, normalized coordinates in the matrix and the radical row -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem scaled (hx : F.T.Weight α x) (c : K) : F.T.Weight α (c • x) := by
  intro t
  rw [map_smul,hx,smul_comm]

theorem long_unit (hab : a.1 ≠ b.1) :
    ∃ x, F.T.Weight (M.c.weight a + M.c.weight b) x ∧ M.P x a b = 1 := by
  have hs := M.c.all_long M.rank.support hab
  have h : ∃ x, F.T.Weight (M.c.weight a + M.c.weight b) x ∧ M.P x a b ≠ 0 := by
    rcases (d.mem_signedRoots _).mp hs with ha|ha
    · let r := M.p.root _ ha
      exact ⟨_,r.plus.vector_weight,left_ne_zero_of_mul ((M.long_product hab ha r).symm ▸ one_ne_zero)⟩
    rw [neg_add,← M.c.weight_mate,← M.c.weight_mate] at ha
    let r := M.p.root _ ha
    have he := M.long_product (a := mate a) (b := mate b) hab ha r
    rw [mate_mate,mate_mate] at he
    refine ⟨_,?_,right_ne_zero_of_mul (he.symm ▸ one_ne_zero)⟩
    have hw := M.opposite r.minus.vector_weight
    rwa [mate_mate,mate_mate] at hw
  obtain ⟨x,hx,hp⟩ := h
  refine ⟨_,scaled hx (M.P x a b)⁻¹,?_⟩
  rw [M.P_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ hp]

theorem short_unit (he : alt = false) (a : Slot n) :
    ∃ x, F.T.Weight (M.c.weight a) x ∧ M.v x a = 1 := by
  have hs := M.c.all_short M.rank.support he a
  have h : ∃ x, F.T.Weight (M.c.weight a) x ∧ M.v x a ≠ 0 := by
    rcases (d.mem_signedRoots _).mp hs with ha|ha
    · let r := M.p.root _ ha
      exact ⟨_,r.plus.vector_weight,left_ne_zero_of_mul ((M.short_product ha r).symm ▸ one_ne_zero)⟩
    rw [← M.c.weight_mate] at ha
    let r := M.p.root _ ha
    have hh := M.short_product ha r
    rw [mate_mate] at hh
    refine ⟨_,?_,right_ne_zero_of_mul (hh.symm ▸ one_ne_zero)⟩
    have hw := M.opposite_short r.minus.vector_weight
    rwa [mate_mate] at hw
  obtain ⟨x,hx,hp⟩ := h
  refine ⟨_,scaled hx (M.v x a)⁻¹,?_⟩
  rw [M.v_smul,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ hp]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
