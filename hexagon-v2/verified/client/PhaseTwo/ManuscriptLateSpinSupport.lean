import PhaseTwo.ManuscriptLateSpinShort

/-! # Corollaries 12.4 and 12.5, tracking the support in the alternating matrix -/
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

variable {u z : Slot n}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem P_torus (hx : x ∈ subgroupLie F.T.τ.range) (a : Slot n) :
    M.P x a (mate a) = F.T.dChar (M.c.weight a) x := by
  rw [P,mate_mate,jetCovector_apply]
  symm
  exact F.T.dChar_eq hx _ fun h => by
    rw [M.V.matrix,M.weights.scale,Pi.smul_apply]
    simp [vec]

theorem P_u (hx : x ∈ subgroupLie F.T.τ.range) (a : Slot n) :
    M.P x a (mate a) = F.T.dChar (M.c.u a.1) x := by
  obtain ⟨i,_|_⟩ := a
  · rw [M.P_symm]
    exact M.P_torus hx (f i)
  exact M.P_torus hx (f i)

theorem long_support (hx : F.T.Weight (M.c.weight a + M.c.weight b) x) (hab : a.1 ≠ b.1)
    (hne : M.P x u z ≠ 0) : (a = u ∧ b = z) ∨ (a = z ∧ b = u) := by
  have he := M.P_weight hx hne
  apply M.c.long_unique hab _ he
  intro hh
  rcases Diagram.same_axis hh with rfl|rfl
  · exact hne (M.P_diag x _)
  rw [M.c.weight_mate,neg_add_cancel] at he
  exact M.c.long_nonzero hab he

theorem long_entry (hx : F.T.Weight (M.c.weight a + M.c.weight b) x) (hab : a.1 ≠ b.1)
    (u z : Slot n) : M.P x u z = if (a = u ∧ b = z) ∨ (a = z ∧ b = u) then M.P x a b else 0 := by
  split
  · next h =>
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact M.P_symm _ _ _
  next h => exact by_contra fun hn => h (M.long_support hx hab hn)

theorem long_v (hx : F.T.Weight (M.c.weight a + M.c.weight b) x) (hab : a.1 ≠ b.1)
    (u : Slot n) : M.v x u = 0 :=
  by_contra fun hn => M.c.long_short hab (M.v_weight hx hn)

theorem short_entry (hx : F.T.Weight (M.c.weight a) x) (u : Slot n) :
    M.v x u = if a = u then M.v x a else 0 := by
  split
  · next h => rw [h]
  next h => exact by_contra fun hn => h (M.c.injective (M.v_weight hx hn))

theorem short_P (hx : F.T.Weight (M.c.weight a) x) (u z : Slot n) : M.P x u z = 0 := by
  by_cases h : u = z
  · subst u; exact M.P_diag _ _
  exact by_contra fun hn => M.c.short_not_sum h (M.P_weight hx hn).symm

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem opposite (hy : F.T.Weight (-(M.c.weight a + M.c.weight b)) y) :
    F.T.Weight (M.c.weight (mate a) + M.c.weight (mate b)) y := by
  rwa [M.c.weight_mate,M.c.weight_mate,← neg_add]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem opposite_short (hy : F.T.Weight (-M.c.weight a) y) :
    F.T.Weight (M.c.weight (mate a)) y := by rwa [M.c.weight_mate]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
