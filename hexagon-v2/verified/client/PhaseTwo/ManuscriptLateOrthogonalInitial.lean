import PhaseTwo.ManuscriptLateOrthogonalInvolution
import PhaseTwo.ManuscriptLateQuadratic

/-! # Theorem 12.6, initial term of the second contraction -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.AffineGroup
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A]

def jet (P : Form n A) (v : G.lie) : Form n K := fun a b => v.val.lin (P a b)

theorem initial_contraction (s : G.Smooth) (P : Form n A) (h : ∀ a b, G.ε (P a b) = 0) :
    G.IsInitial s 2 (contraction P) (contraction fun a b => G.linearJet (P a b)) := by
  have hi (a b : Slot n) : G.IsInitial s 1 (P a b) (G.linearJet (P a b)) := by
    have hm : P a b ∈ G.m^1 := by rw [pow_one,G.mem_m,h]
    exact ⟨hm,(congrArg (G.adicIso s) (G.linearSymbol_mem hm).symm).trans
      (G.adicIso_linearSymbol s _)⟩
  apply IsInitial.sum
  intro i _
  apply IsInitial.sum
  intro j _
  split
  · exact (((hi _ _).mul (hi _ _)).add ((hi _ _).mul (hi _ _))).add ((hi _ _).mul (hi _ _))
  exact ⟨Ideal.zero_mem _,(G.initial_zero_iff s _).mpr (Ideal.zero_mem _)⟩

theorem corrected_initial (s : G.Smooth) (N : Form n A) (w : Space n A)
    (h : ∀ a b, G.ε (N a b) = 0) (hw : ∀ a, G.ε (w a) = 0) :
    G.IsInitial s 2 (contraction (corrected N w))
      (contraction fun a b => G.linearJet (leading N a b)) := by
  have hm (a b : Slot n) : G.ε (corrected N w a b) = 0 := by
    simp [corrected,half,h,hw]
  have he (a b : Slot n) : G.linearJet (corrected N w a b) = G.linearJet (leading N a b) := by
    simp [corrected,half,leading,G.linearJet_product,h,hw]
  simpa only [he] using initial_contraction s (corrected N w) hm

theorem jet_contraction (N : Form n A) (v : G.lie) :
    G.model.atVector v (contraction fun a b => G.linearJet (leading N a b)) =
      contraction (leading (jet N v)) := by
  rw [show G.model.atVector v _ = _ from contraction_map (G.model.atVector v).toRingHom
    (fun a b => G.linearJet (leading N a b))]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,leading,G.linearJet_apply,
    Restricted.atVector_linear,G.jetCovector_apply]
  rfl

theorem polarization [IsAlgClosed K] (red : G.Reductive)
    (hr : IsReduced (A ⧸ Inversion.equations G.σ)) (N : Form n A) (w : Space n A)
    (h : ∀ a b, G.ε (N a b) = 0) (hw : ∀ a, G.ε (w a) = 0)
    (hz : ∀ g : G.Point K, g^2 = 1 → g.eval (contraction (corrected N w)) = 0)
    {r : ℕ} (T : G.Torus r) {x y : G.lie} (hx : x ∈ subgroupLie T.τ.range)
    (hy : y ∈ subgroupLie T.τ.range) :
    contraction (leading (jet N (x+y))) =
      contraction (leading (jet N x)) + contraction (leading (jet N y)) := by
  have hh : contraction (corrected N w) ∈ (Inversion.equations G.σ).radical :=
    (Vertex.vanishes_iff_radical K _ _).mp fun f hf => hz ⟨f⟩ ((raw_group_test _).mp hf)
  have he : contraction (corrected N w) ∈ Inversion.equations G.σ := by
    obtain ⟨k,hk⟩ := hh
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact IsNilpotent.eq_zero ⟨k,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hk⟩
  have hp := quadratic_initial (G := G) red.smooth he
  have hq := G.initial_homogeneous red.smooth (raw_group_order G he)
  obtain ⟨_,hi⟩ := corrected_initial red.smooth N w h hw
  rw [hi] at hp hq
  simpa only [jet_contraction] using quadratic_polarization T hx hy hq hp

end
end PhaseTwo.ManuscriptLate.Orthogonal
