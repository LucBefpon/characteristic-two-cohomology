import PhaseTwo.IsotypicCell
import PhaseTwo.IsotypicOrbitAction

/-! # Dimension formulas for one weight, one orbit and its ground summand -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open GroundFiltration GroundSection
variable {E B N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {W : G.frobeniusTwist.Representation N} {m : ℤ} {c : F.P → ℕ}
    (s : Split d W m c)
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.frobeniusTwist.Isomorphism (H.extendField E)}
open HeightKernel GaloisLayer
namespace Grouped
variable {s} {a : Decomposition V P Q} (g : Grouped j s a)

open Module

theorem cell_rank (i : ↥s.support) :
    finrank E (g.cell i) = c i.val * finrank E (GroundSection.induced d i.val) := by
  have := s.finite i.val i.property
  rw [(g.cellEquiv i).finrank_eq,Module.finrank_pi_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem orbit_cell_rank {i l : ↥s.support} (h : g.index i = g.index l) :
    c i.val * finrank E (GroundSection.induced d i.val) =
      c l.val * finrank E (GroundSection.induced d l.val) := by
  rw [← g.cell_rank,← g.cell_rank]
  obtain ⟨τ,rfl⟩ := (g.orbit i l).mp h
  exact g.cell_finrank τ l

theorem induced_rank {i l : ↥s.support} (h : g.index i = g.index l)
    (hc : c i.val = c l.val) :
    finrank E (GroundSection.induced d i.val) = finrank E (GroundSection.induced d l.val) :=
  Nat.eq_of_mul_eq_mul_left ((s.positive _).mp i.property) (by
    simpa only [hc] using g.orbit_cell_rank h)

theorem space_rank (u : a.I) :
    finrank K (a.space u) = ∑ i : {l : ↥s.support // g.index l = u},
      c i.val.val * finrank E (GroundSection.induced d i.val.val) := by
  let _ (i : {l : ↥s.support // g.index l = u}) :
      Module.Finite E (GroundSection.induced d i.val.val) := s.finite _ i.val.property
  rw [ABDimension.finrank_scalar (g.extension u),Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem space_rank_eq (i : ↥s.support) :
    finrank K (a.space (g.index i)) =
      Fintype.card {l : ↥s.support // g.index l = g.index i} *
        (c i.val * finrank E (GroundSection.induced d i.val)) := by
  rw [g.space_rank,← smul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_congr rfl fun l _ => g.orbit_cell_rank l.property

end Grouped
end
end PhaseTwo.Isotypic
