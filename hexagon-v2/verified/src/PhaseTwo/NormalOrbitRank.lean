import PhaseTwo.NormalOrbitCell

/-! # Ranks over K from the supported highest-weight orbits -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

namespace Grouped
variable (g : Grouped j s a) (u : a.I)

open Module

variable [Algebra.FiniteType E C] [CharP L 2] {σ : (splitTorus E F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
    (red : G.Reductive)
include hs red

theorem geometric_rank {i l : ↥s.support} (h : g.index i = g.index l) :
    finrank L (d.nabla i.val.val) = finrank L (d.nabla l.val.val) := by
  rw [← (section_rank hs red d i.val.val).2,← (section_rank hs red d l.val.val).2]
  exact g.induced_rank h

theorem space_rank :
    finrank K (a.space u) = ∑ i : {l : ↥s.support // g.index l = u},
      finrank L (d.nabla i.val.val.val) := by
  let _ (i : {l : ↥s.support // g.index l = u}) :
      Module.Finite E (induced d i.val.val.val) := (section_rank hs red d i.val.val.val).1
  rw [ABDimension.finrank_scalar (g.extension u),Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => (section_rank hs red d i.val.val.val).2

theorem space_rank_eq (i : ↥s.support) :
    finrank K (a.space (g.index i)) =
      Fintype.card {l : ↥s.support // g.index l = g.index i} *
        finrank L (d.nabla i.val.val) := by
  rw [g.space_rank _ hs red,← smul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_congr rfl fun l _ => g.geometric_rank hs red l.property

end Grouped
end PhaseTwo.NormalOrbit
