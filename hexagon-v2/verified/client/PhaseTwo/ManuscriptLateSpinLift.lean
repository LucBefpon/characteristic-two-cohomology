import PhaseTwo.ManuscriptLateSpinRealize

/-! # Corollaries 12.4 and 12.5, every alternating matrix of trace zero lifts -/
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

theorem diagonal_entry (x : torusLie F) (p : Form n K) (h : Alternating p)
    (hx : ∀ j, F.T.dChar (M.c.u j) x = p (e j) (f j)) (a b : Slot n) :
    M.P x a b + (upper p a b + upper p b a) = p a b := by
  rcases lt_trichotomy a.1 b.1 with hv|he|hv
  · rw [M.toral_P (F.T.tangent_weight_zero x.property) hv.ne,zero_add,upper,
      ite_eq_left hv,upper,ite_eq_right hv.not_gt,add_zero]
  · rw [upper,upper,ite_eq_right (not_lt_of_ge he.ge),ite_eq_right (not_lt_of_ge he.le),
      add_zero,add_zero]
    rcases Diagram.same_axis he.symm with rfl|h'
    · rw [h.diag,M.P_diag]
    rw [h',M.P_u x.property,hx]
    obtain ⟨i,_|_⟩ := a
    · rfl
    exact h.symm _ _
  rw [M.toral_P (F.T.tangent_weight_zero x.property) hv.ne.symm,zero_add,upper,
    ite_eq_right hv.not_gt,upper,ite_eq_left hv,zero_add,h.symm]

theorem realize (p : Form n K) (h : Alternating p) (hz : ∑ i, p (e i) (f i) = 0)
    (w : Space n K) (he : alt = true → w = 0) (t : K) :
    ∃ x, M.P x = p ∧ M.v x = w ∧ M.t x = t := by
  obtain ⟨x,hx,hx'⟩ := M.toral_lift (fun i => p (e i) (f i)) t
  simp only [hz,zero_mul,add_zero] at hx'
  obtain ⟨y,hy,hyv,hyp⟩ := M.long_lift p
  obtain ⟨z,z0,zp,zv⟩ := M.short_lift w he
  refine ⟨x.val + y + z,?_,?_,by rw [map_add,map_add,hx,hy,z0,add_zero,add_zero]⟩
  · funext a b
    simp only [M.P_add,Pi.add_apply,zp,add_zero,hyp]
    exact M.diagonal_entry x p h hx' _ _
  funext a
  simp only [M.v_add,Pi.add_apply,zv,hyv,M.toral_v (F.T.tangent_weight_zero x.property),
    zero_add]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
