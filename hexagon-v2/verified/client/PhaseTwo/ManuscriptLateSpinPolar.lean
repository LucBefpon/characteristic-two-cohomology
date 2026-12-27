import PhaseTwo.ManuscriptLateSpinLong

/-! # Corollaries 12.4 and 12.5, polarization of the scalar component -/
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

def evenPair (x y : G.lie) :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then
    M.P x (e i) (e j) * M.P y (f i) (f j) + M.P x (f i) (f j) * M.P y (e i) (e j) else 0

def B (x y : G.lie) := M.evenPair x y + polar (M.v x) (M.v y)

def Q (x : G.lie) :=
  (∑ i : Fin n, ∑ j : Fin n, if i < j then M.P x (e i) (e j) * M.P x (f i) (f j) else 0) +
    quad (M.v x)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
variable (x y z : G.lie)

theorem P_add : M.P (x+y) = M.P x + M.P y := by
  funext a b
  exact map_add (G.jetCovector _) _ _

theorem v_add : M.v (x+y) = M.v x + M.v y := by
  funext a
  exact map_add (G.jetCovector _) _ _

theorem P_smul (u : K) : M.P (u • x) = u • M.P x := by
  funext a b
  exact map_smul (G.jetCovector _) _ _

theorem v_smul (u : K) : M.v (u • x) = u • M.v x := by
  funext a
  exact map_smul (G.jetCovector _) _ _

theorem B_symm : M.B x y = M.B y x := by
  rw [B,B,polar_symm]
  apply congrArg (· + _)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring

theorem B_add : M.B (x+y) z = M.B x z + M.B y z := by
  rw [B,B,B,M.v_add,polar_add,add_add_add_comm (M.evenPair x z)]
  apply congrArg (· + _)
  simp only [evenPair,M.P_add,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring

theorem B_smul (u : K) : M.B (u • x) y = u * M.B x y := by
  rw [B,B,M.v_smul,polar_smul,mul_add]
  apply congrArg (· + _)
  simp only [evenPair,M.P_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring

theorem Q_add : M.Q (x+y) = M.Q x + M.Q y + M.B x y := by
  rw [Q,Q,Q,B,M.v_add,quad_add,add_add_add_comm _ (quad (M.v x)),
    add_add_add_comm _ (quad (M.v x) + quad (M.v y))]
  apply congrArg (· + _)
  simp only [evenPair,M.P_add,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
