import PhaseTwo.ManuscriptEarlySpecialNormalized
import PhaseTwo.ManuscriptEarlySpecialCupMinor

/-! # Restriction of the coefficients and lifting the middle minor to cohomology -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

theorem reverse_longest : (flag K n).Implements (reversePt K n) (data K n).w₀.toLinearMap := by
  intro t
  let v := pullPoints K (data K n).w₀.toLinearMap t
  refine ⟨v,?_,fun a => (character_pull _ t a).symm⟩
  apply (points K n K).injective
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change points K n K ((permPt K Fin.revPerm)⁻¹ * (torus K n).τ t * permPt K Fin.revPerm) i j =
    points K n K ((torus K n).τ v) i j
  rw [permPt_conj_diag,torus_matrix,diagonal_apply,diagonal_apply]
  change (if i.rev = j.rev then (value t i.rev).val else 0) = _
  have he : character (letter i) v = character ((data K n).w₀ (letter i)) t :=
    character_pull _ t _
  rw [longest_letter,character_letter,character_letter] at he
  simp only [he,Fin.rev_inj]

def minorN (n r : ℕ) : N K n := lowerLeft r (Matrix.of (z K n))

omit [IsAlgClosed K] [NeZero n] in
theorem minorN_eval (x : Null (group K n)) (r : ℕ) :
    coneEval x.val x.property (minorN K n r) = lowerLeft r (tangent K n x.val) := by
  have he : (coneEval x.val x.property).toRingHom.mapMatrix (Matrix.of (z K n)) =
      tangent K n x.val := by
    ext i j
    exact z_eval K n x.val x.property i j
  exact (corner_map _ _ (coneEval x.val x.property).toRingHom).trans (by rw [he])

def minorI (n r : ℕ) : loci K n := Inversion.restrict (group K n).σ (coefficient K n r)

theorem translate_minor {r : ℕ} (hr : 2*r ≤ n+1) :
    translate K (minorI K n r) = minorN K n r := by
  apply cone_ext
  intro x
  rw [translate_pull K,minorI,involutionEval_restrict,coefficient_apply,corner_pair K x hr,
    minorN_eval]

theorem paired_restriction {r : ℕ} (hr : r ≤ n+1) :
    minorI K n r * minorI K n (n+1-r) = (minorI K n r)^2 := by
  have he : minorI K n (n+1-r) = minorI K n r := by
    apply (translate_pull K).injective
    apply cone_ext
    intro x
    rw [translate_pull K,translate_pull K,minorI,minorI,involutionEval_restrict,
      involutionEval_restrict,← coefficient_inv K hr,← Point.inv_eval]
    have hi := (expPoint (reductive K n) x).property
    rw [pow_two] at hi
    rw [inv_eq_of_mul_eq_one_right hi]
  rw [he,pow_two]

def fixedMinor {s : ℕ} (hs : 2*s = n+1) :
    Frontier.Tate.fixedRing (group K n).σ.toRingHom :=
  ⟨coefficient K n s,show (group K n).σ (coefficient K n s) = coefficient K n s from by
    rw [coefficient_inv K (by omega : s ≤ n+1),show n+1-s = s by omega]⟩

def middleLift {s : ℕ} (hs : 2*s = n+1) : Cup K n :=
  Untwist.of K _ ((group K n).barExt.symm
    ((CharTwo.Extension.Splitting.canonicalSplittingAlgClosed (reductive K n)).symm
      (Symbol.cls _ (fixedMinor K hs))))

theorem middleLift_eval {s : ℕ} (hs : 2*s = n+1) :
    (group K n).evalH (Untwist.val (middleLift K hs)) = minorN K n s := by
  rw [← translate_minor K hs.le]
  apply cone_ext
  intro x
  rw [translate_pull K]
  exact (expPoint_eval (reductive K n) x (Symbol.cls _ (fixedMinor K hs))).symm

end
end PhaseTwo.Manuscript.Special
