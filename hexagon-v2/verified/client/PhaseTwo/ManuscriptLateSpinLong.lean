import PhaseTwo.ManuscriptLateSpinSupport

/-! # Corollaries 12.4 and 12.5, normalization on opposite long-root lines -/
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

theorem long_product (hab : a.1 ≠ b.1) (ha : M.c.weight a + M.c.weight b ∈ d.roots)
    (r : d.Root (M.c.weight a + M.c.weight b)) :
    M.P r.plus.vector a b * M.P r.minus.vector (mate a) (mate b) = 1 := by
  have h₁ := r.plus.vector_weight
  have h₂ := M.opposite r.minus.vector_weight
  have hz (k : Slot n) : M.P r.minus.vector a (mate k) = 0 := by
    by_contra hn
    rcases M.long_support h₂ hab hn with ⟨h,_⟩|⟨_,h⟩
    · exact mate_ne a h
    exact (show a.1 ≠ (mate b).1 from hab) (congrArg Prod.fst h.symm)
  have he : M.P (G.model.ad r.minus.vector r.plus.vector) a (mate a) = 1 := by
    rw [r.coroot_bracket ha,M.P_u r.coroot_mem,r.coroot_pair,M.c.long_pair hab ha,
      signAt,ite_eq_left rfl,signAt,ite_eq_right hab.symm,add_zero]
    split <;> simp [CharTwo.neg_eq]
  rw [M.P_bracket,Finset.sum_eq_single_of_mem (mate b) (Finset.mem_univ _)] at he
  · rw [hz,zero_mul,zero_add,mate_mate,M.P_symm r.minus.vector] at he
    exact he
  intro k _ hk
  rw [hz,zero_mul,zero_add]
  apply mul_eq_zero_of_left
  by_contra hn
  rcases M.long_support h₁ hab hn with ⟨_,h⟩|⟨_,h⟩
  · exact hk ((mate_mate k).symm.trans (congrArg mate h.symm))
  exact hab (congrArg Prod.fst h.symm)

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
