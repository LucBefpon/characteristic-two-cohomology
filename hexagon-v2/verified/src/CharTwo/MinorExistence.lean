import CharTwo.MinorBlock
import CharTwo.SectionData
import CharTwo.SymbolRankOneGauss

/-!
# Nonvanishing of the induced spaces on the comparison monoid

The characteristic-two determinant calculation supplies a section on
each face. Saturation and induction on the faces then give the full
monoid, independently of any ordinary character or dimension formula.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {p : d.RootGroups} (h : p.RootSpaces)

namespace RootGroups.RootSpaces

open Block

theorem minor_form (sep : G.separating) (i : d.Λ) :
    F.Minor (d.determinantWeight i.val) (form h i) where
  norm := by
    rw [← G.regular_one,eval,matrix_one,Matrix.det_one]
  upper u hu := by
    apply sep
    intro g
    change G.regular _ g = G.regular _ g
    rw [G.regular_left,eval,eval,det_upper h i (unipotents_inv hu)]
  torus t := by
    apply sep
    intro g
    change G.regular _ g = G.regular _ g
    rw [G.regular_right,eval,det_torus,map_smul,Pi.smul_apply,eval,smul_eq_mul]
  lower v hv := by
    apply sep
    intro g
    change G.regular _ g = G.regular _ g
    rw [G.regular_right,eval,eval,det_lower h i hv]

variable (hc : F.T.SelfCentralizing) (red : G.Reductive)
include h hc red

theorem realize (i : d.Λ) : F.Realized i.val :=
  h.all_realized hc red (fun j => ⟨form h j,h.minor_form (G.separating_of_smooth red.smooth) j⟩) i

theorem sections (i : d.Λ) : G.Induced d.weights i.val ≠ ⊥ :=
  h.sections_of_minors hc red
    (fun j => ⟨form h j,h.minor_form (G.separating_of_smooth red.smooth) j⟩) i

end RootGroups.RootSpaces

namespace RootRank
variable (r : d.RootRank) (hr : d.NoDouble) (red : G.Reductive)
include r hr red

theorem sections (i : d.Λ) : G.Induced d.weights i.val ≠ ⊥ := by
  let := red.domain
  exact (r.spaces hr).sections r.central red i

def sectionData : d.SectionData := by
  let := red.domain
  exact (r.spaces hr).sectionData r.central (r.sections hr red)

end RootRank

end
end CharTwo.AffineGroup.Flag.Data
