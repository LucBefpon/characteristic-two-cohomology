import RealizationExchange
import RealizationMatched

/-! # A matched characteristic-zero affine group for arbitrary source data

The target chart uses the original integral character lattice. The
positive-root specification, every reflection, maximality of the torus
and both Borel conditions have been checked on the constructed group.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData Construction
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

namespace Construction.Operators
variable [Infinite K] {L M : Type} [Field L] [CharZero L] [IsAlgClosed L]
  [AddCommGroup M] [Module L M] [Module.Finite L M] (S : Operators d L M)
  (hs : d.RootSupport) (hd : d.NoDouble) (he : d.Expansion)

def flag : S.algebraic.Flag where
  rank := F.rank
  T := S.T
  maximal := S.maximal hs.positive
  plus := S.T.half d.twiceRho
  minus := S.T.half (-d.twiceRho)
  positive := S.borel hs hd
  negative := S.opposite_borel hs hd
  opposite := S.T.half_intersection _

def data : (S.flag hs hd).Data where
  roots := d.roots
  positive := S.positive_iff hs hd
  coroot := d.coroot
  reflection := fun a ha => ⟨(d.reflection a ha).1,S.algebraic_reflection hs hd ha⟩
  w₀ := d.w₀
  longest := by
    obtain ⟨n,hn,hw⟩ := S.exchange hs hd
    rw [d.expansion_iff.mp he] at hw
    exact ⟨n,hn,hw⟩
  cascade := d.cascade
  recursion := d.recursion

def matching : Match d (S.data hs hd he) where
  wt := LinearEquiv.refl ℤ F.P
  positive := fun _ => Iff.rfl
  coroot := fun _ _ _ => rfl

#print axioms flag
#print axioms data
#print axioms matching
end Construction.Operators

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem exists_match (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (red : G.Reductive)
    (d : F.Data) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra L B) (_ : Algebra.FiniteType L B) (_ : IsDomain B)
      (H : AffineGroup L B) (D : H.Flag) (E : D.Data), Nonempty (Match d E) := by
  obtain ⟨hs,he⟩ := d.index_geometry red
  obtain ⟨_,hd,_,_⟩ := reductive_root_hypotheses d red
  obtain ⟨M,_,_,_,⟨S⟩⟩ := fullOperators L hs hd
  exact ⟨MatrixHull.Coord S.group,inferInstance,inferInstance,MatrixHull.finiteType S.group,
    S.domain hs.positive,S.algebraic,S.flag hs hd,S.data hs hd he,⟨S.matching hs hd he⟩⟩

#check @exists_match
#print axioms exists_match
end PhaseTwo.Manuscript.Forms
