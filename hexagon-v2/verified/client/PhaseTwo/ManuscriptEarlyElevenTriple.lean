import PhaseTwo.ManuscriptEarlyElevenCartan
import PhaseTwo.ManuscriptEarlyElevenBracket
import PhaseTwo.ManuscriptEarlyElevenConjugate

/-! # The simple pair at the ends of the two short strings -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

theorem short_pair (hs : d.RootSupport) (hd : d.NoDouble)
    (ha : a ∈ simpleRoots d.roots) (hb : b ∈ simpleRoots d.roots)
    (h : pair b (d.coroot a) = -1) (r : d.Root a) (s : d.Root b) :
    move r.n (vectors s) =
      (G.model.ad s.plus.vector r.plus.vector,G.model.ad s.minus.vector r.minus.vector) := by
  have ha' := (mem_simpleRoots.mp ha).1
  refine Prod.ext (short_plus hs hd ha' h (no_simple_difference hb ha) s.plus.vector_weight r)
    (short_minus hs hd ha' ?_ ?_ s.minus.vector_weight r)
  · rw [signedCoroot_neg hs.signed (positive_signed ha'),signedCoroot_of_mem_roots d ha',
      neg_pair,pair_neg,neg_neg,h]
  · rw [sub_neg_eq_add,neg_add_eq_sub]
    exact no_simple_difference ha hb

theorem pair_interchange (hs : d.RootSupport) (hd : d.NoDouble)
    (ha : a ∈ simpleRoots d.roots) (hb : b ∈ simpleRoots d.roots)
    (hx : pair b (d.coroot a) = -1) (hy : pair a (d.coroot b) = -1)
    (r : d.Root a) (s : d.Root b) : move r.n (vectors s) = move s.n (vectors r) := by
  rw [short_pair hs hd ha hb hx,short_pair hs hd hb ha hy,G.model.ad_symm s.plus.vector,
    G.model.ad_symm s.minus.vector]

end
end PhaseTwo.Manuscript.Parabolic
