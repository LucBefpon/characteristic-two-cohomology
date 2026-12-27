import PhaseTwo.ManuscriptLateSpinAction

/-! # Corollaries 12.4 and 12.5, conjugation preserves the rank bound -/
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
open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
variable {r : ℕ} {p : Pf.Mat n K} {w : SO.Vec n K}
open CharTwo.AstraSprint.Lines
open Spin (parameter Cover equation)
open SO (RankPoint Locus locusIdeal)
open Pf (Polys evaluation)

theorem coeff_conjugate (g : G.Point K) (i j : SO.Index n alt) :
    (AffineGroup.conjugate g⁻¹).pull (M.coeff i j) =
      ∑ k, ∑ l, (M.action g i l * M.action g⁻¹ k j) • M.coeff l k := by
  apply M.sep
  intro h
  rw [localAd_pull]
  change M.action (g*h*g⁻¹) i j = _
  rw [M.action_mul,M.action_mul]
  simp only [Matrix.mul_apply,map_sum,map_smul,smul_eq_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  change M.action g i l * M.action h l k * _ = _ * M.action h l k
  ring

theorem conjugate (g : G.Point K) (x : G.lie) :
    M.op (localAd g x) = M.action g * M.op x * M.action g⁻¹ := by
  ext i j
  rw [M.tangent,localAd,Hom.tangent_apply,M.coeff_conjugate]
  simp only [Matrix.mul_apply,map_sum,map_smul,smul_eq_mul,Finset.sum_mul,M.tangent]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem rank_bound (g : G.Point K) (x : G.lie) :
    (M.op (localAd g x)).rank ≤ (M.op x).rank := by
  rw [M.conjugate]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem stable (hx : M.On r x) (g : G.Point K) : M.On r (localAd g x) :=
  ⟨by rw [localAd_sq,hx.1,map_zero],(M.rank_bound g x).trans hx.2⟩

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
