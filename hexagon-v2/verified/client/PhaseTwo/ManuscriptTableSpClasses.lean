import PhaseTwo.ManuscriptTableSp
import PhaseTwo.ManuscriptTableSpLifts

/-! # §9, the orbits represented by the Sp₄ rows -/
namespace PhaseTwo.ManuscriptTable
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.ManuscriptOrbit
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span

universe v

namespace Sp

namespace Based
variable (B : Based d) (red : G.Reductive) {a b c : G.Point K}
    (ha : F.Implements a B.long.toLinearMap) (hi : a^2 = 1)
    (hb : F.Implements b B.short.toLinearMap) (hj : b^2 = 1)
    (hc : F.Implements c d.w₀.toLinearMap) (hk : c^2 = 1)
include red ha hi hb hj hc hk

/-- The three Weyl representatives account for all
nonidentity involutions, for arbitrary choices of their lifts. -/
theorem group_orbits (y : G.Point K) (hy : y^2 = 1) (hne : y ≠ 1) :
    IsConj y a ∨ IsConj y b ∨ IsConj y c := by
  obtain ⟨n,hn,hn',_,w,hw,_⟩ := exists_open_normalizer red d y hy
  have he : w ≠ LinearEquiv.refl ℤ F.P := by
    intro he
    have h := trivial_lift red d hw ((invol_iff _).mpr hn') he
    obtain ⟨g,hg⟩ := isConj_iff.mp hn.symm
    rw [h,mul_one,mul_inv_cancel] at hg
    exact hne hg.symm
  rcases (table.{0} red B).exhaustive (weyl_of_normalizer red d hw hn') he with h|h|rfl
  · exact Or.inl (hn.trans (h.lifts red hw ha ((invol_iff _).mpr hn') hi))
  · exact Or.inr (Or.inl (hn.trans (h.lifts red hw hb ((invol_iff _).mpr hn') hj)))
  exact Or.inr (Or.inr (hn.trans (conjugate_lifts red d hw hc hn' ((invol_iff _).mp hk))))

/-- The Lie side under the equivariant correspondence of Theorem D. -/
theorem lie_orbits (x : Null G) (hne : x.val ≠ 0) :
    (∃ g : G.Point K, x.val = localAd g (psiPoint red ⟨a,hi⟩).val) ∨
    (∃ g : G.Point K, x.val = localAd g (psiPoint red ⟨b,hj⟩).val) ∨
    (∃ g : G.Point K, x.val = localAd g (psiPoint red ⟨c,hk⟩).val) := by
  have he : (expPoint red x).val ≠ 1 := by
    intro he
    have hx : x = ⟨0,G.local_rsq_zero⟩ :=
      (expEquiv red).injective (Subtype.ext (he.trans (expPoint_zero red).symm))
    exact hne (congrArg Subtype.val hx)
  have transfer {u : G.Point K} (hu : u^2 = 1) (h : IsConj (expPoint red x).val u) :
      ∃ g : G.Point K, x.val = localAd g (psiPoint red ⟨u,hu⟩).val := by
    obtain ⟨g,hg⟩ := isConj_iff.mp h.symm
    have ht : x = tr (psiPoint red ⟨u,hu⟩) g := by
      apply (expEquiv red).injective
      apply Subtype.ext
      change (expPoint red x).val = (expPoint red (tr (psiPoint red ⟨u,hu⟩) g)).val
      have ht' := (expPoint_equivariant red g (psiPoint red ⟨u,hu⟩)).symm
      rw [expPoint_psiPoint] at ht'
      exact hg.symm.trans ht'
    exact ⟨g,congrArg Subtype.val ht⟩
  exact (B.group_orbits red ha hi hb hj hc hk _ (expPoint red x).property he).imp
    (transfer hi) (Or.imp (transfer hj) (transfer hk))

/-- The first two rows are distinguished by rank and the last row
from either of the first two by dimension. -/
theorem distinct_orbits :
    ¬ IsConj a b ∧ ¬ IsConj a c ∧ ¬ IsConj b c := by
  let x := psiPoint red ⟨a,hi⟩
  let y := psiPoint red ⟨b,hj⟩
  have hx : IsConj (expPoint red x).val a := by rw [show expPoint red x = ⟨a,hi⟩ from expPoint_psiPoint red _]
  have hy : IsConj (expPoint red y).val b := by rw [show expPoint red y = ⟨b,hj⟩ from expPoint_psiPoint red _]
  obtain ⟨h₁,h₂,_,_,_,_,_,_,hlt,_⟩ := B.four_dimensional red ha hi hb hj hx hy
  have hl := longest_row.{0} B red
  have hs (z : Null G) (h : IsConj (expPoint red z).val c) :
      ringKrullDim (Coord z.property) ≠ 4 := by
    rw [(dimension_of_pair red d hc hk z h).1,hl.pairs,hl.minus,hl.obstruction]
    norm_num
  exact ⟨hlt,fun h => hs x (hx.trans h) h₁,fun h => hs y (hy.trans h) h₂⟩

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
