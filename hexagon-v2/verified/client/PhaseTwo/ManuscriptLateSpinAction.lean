import PhaseTwo.ManuscriptLateSpinSource

/-! # Corollaries 12.4 and 12.5, the orthogonal vector module and its tangent action -/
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
open SO (Index Tail)
open Algebra.TensorProduct

def coeff : SO.End n alt A := Matrix.fromBlocks (Sp.matrix M.V) 0
  (Matrix.replicateRow (Tail alt) fun i => M.w ((Sp.order n).symm i)) 1

def action (g : G.Point K) : SO.End n alt K := M.coeff.map g.eval

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem coeff_w (j : Tail alt) (a : Slot n) :
    M.coeff (.inr j) (.inl (Sp.place a)) = M.w a :=
  congrArg M.w ((Sp.order n).symm_apply_apply a)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem coeff_p (a b : Slot n) :
    M.coeff (.inl (Sp.place b)) (.inl (Sp.place a)) = M.V.mat a b :=
  Sp.matrix_entry M.V a b

theorem action_mul (g h : G.Point K) : M.action (g*h) = M.action g * M.action h := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  cases j with
  | inr j =>
    cases i <;> simp [action,coeff,Matrix.one_apply]
  | inl j =>
    obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 j
    rw [← Equiv.sum_comp (Sp.order n)]
    cases i with
    | inl i =>
      obtain ⟨b,rfl⟩ := (Sp.place_bijective n).2 i
      have hz (k : Tail alt) : M.action g (.inl (Sp.place b)) (.inr k) = 0 := map_zero g.eval
      simp only [hz,zero_mul,Finset.sum_const_zero,add_zero]
      simp only [action,Matrix.map_apply,
        show ⇑(Sp.order n) = Sp.place from rfl,M.coeff_p,Point.mul_eval,Sp.model_comul M.V M.sep,
        map_sum,productMap_apply_tmul]
    | inr i =>
      have ho (k : Tail alt) : M.action g (.inr i) (.inr k) = if i = k then (1:K) else 0 := by
        simp [action,coeff,Matrix.one_apply]
      simp only [ho,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      simp only [action,Matrix.map_apply,show ⇑(Sp.order n) = Sp.place from rfl,M.coeff_p,
        M.coeff_w,M.w_product]
      exact add_comm _ _

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem J_column (a : Slot n) (i : Letter n) :
    sympJ K n i (Sp.place a) = if i = Sp.place (mate a) then 1 else 0 := by
  rw [Pf.j_symmetric]
  obtain ⟨i,_|_⟩ := a
  · exact Pf.e_entry _ _
  exact Pf.f_entry _ _

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem tangent (x : G.lie) (i j : Index n alt) :
    M.op x i j = x.val.lin (M.coeff i j) := by
  have h0 := ((mem_lie _).mp x.property).one
  cases j with
  | inr j =>
    cases i <;> simp [op,SO.blocks,coeff,Matrix.one_apply,apply_ite x.val.lin,h0]
  | inl j =>
    obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 j
    cases i with
    | inl i =>
      obtain ⟨b,rfl⟩ := (Sp.place_bijective n).2 i
      simp only [op,SO.blocks,Matrix.fromBlocks_apply₁₁,Matrix.mul_apply,J_column,mul_ite,
        mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,M.coeff_p,M.mat_place]
      rw [P,mate_mate,jetCovector_apply]
    | inr i =>
      simp only [op,SO.blocks,Matrix.fromBlocks_apply₂₁,Matrix.mul_apply,J_column,mul_ite,
        mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,M.coeff_w,
        Matrix.replicateRow_apply,M.row_place]
      rw [v,mate_mate,jetCovector_apply]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
