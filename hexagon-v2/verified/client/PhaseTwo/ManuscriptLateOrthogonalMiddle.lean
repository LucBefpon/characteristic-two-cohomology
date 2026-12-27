import PhaseTwo.ManuscriptLateOrthogonalStrings
import PhaseTwo.ACMiddle
import PhaseTwo.ACSpinTable

/-! # Theorem 12.6, the quadratic last string for type B

The zero-weight coefficient would be fixed by every simple root group.
On the short root this follows by translation, on the others by length.
-/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}
open CharTwo.PhaseTwo.AC
open CharTwo.Symbol CharTwo.Highest CharTwo.AstraSprint.Lines
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
variable {lam α : F.P} {p : d.RootGroups} [CharP K 2] [IsAlgClosed K]
  [Algebra.FiniteType K A]

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem edge_ne {r : d.Root α} {u v : A} {m : ℕ} (h : StringEdge r m u v) (hu : u ≠ 0) :
    v ≠ 0 := by
  intro hv
  have he := h.raise 1
  rw [hv,map_zero,one_pow,one_smul,zero_add] at he
  exact hu he.symm

theorem quadratic_last {s : Node d} (red : G.Reductive) (p : d.RootGroups)
    (hl : lam ≠ 0) (hh : ∀ i : Node d, i ≠ s → d.metric s.val s.val < d.metric i.val i.val)
    {u : A} (hu : Extreme d lam s.val u) :
    ∃ w : A, Extreme d lam (-s.val) w ∧ StringEdge (rootAt p s) 2 u w := by
  let r := rootAt p s
  have ha := node_root s
  have sep := G.separating_of_smooth red.smooth
  let v := lineCoeff r.minus 1 u
  let w := lineCoeff r.minus 2 u
  have hup := (hu.plus_bound red r ha (m := 0) (by rw [diag_pair]; decide)).constant sep
  have hdown : ∀ t : K, G.regularL (r.minus.u t) u = u + t • v + t^2 • w :=
    (hu.minus_bound red r ha (m := 2) (by rw [diag_pair]; decide)).quadratic sep
  have hraise := quadratic_reverse red hu ha hdown
  have hw : Extreme d lam (-s.val) w := by
    have hw' := hu.line r.minus sep 2
    rw [two_smul,← add_assoc,add_neg_cancel,zero_add] at hw'
    refine ⟨hw',?_⟩
    rw [metric_neg,d.metric_symm s.val,metric_neg,neg_neg,hu.norm]
  have hdn := (hw.minus_bound red r ha (m := 0)
    (by rw [neg_pair,diag_pair]; decide)).constant sep
  have hv : SectionWeight d lam 0 v := by
    have hv' := hu.line r.minus sep 1
    rw [one_smul,add_neg_cancel] at hv'
    exact hv'
  have hz : v = 0 := by
    apply hv.neutral_zero red p hl
    intro i
    by_cases hi : i = s
    · subst i; exact ⟨quadratic_fixed r.plus hraise hup,quadratic_fixed r.minus hdown hdn⟩
    have hlt := hu.norm.symm.trans_lt (hh i hi)
    exact ⟨hv.large red _ hlt,hv.large red _ (by
      rw [metric_neg,d.metric_symm i.val,metric_neg,neg_neg]; exact hlt)⟩
  refine ⟨w,hw,hup,hdn,fun t => ?_,fun t => ?_⟩
  · rw [hraise,hz,smul_zero,add_zero]
  rw [hdown,hz,smul_zero,add_zero]

end
end PhaseTwo.ManuscriptLate.Orthogonal
