import PhaseTwo.ManuscriptEarlySpecialMiddlePermutation
import PhaseTwo.ManuscriptEarlySpecialMultiplet

/-! # The torus weight of the middle lift in the inverse twist -/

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

open CharTwo.Highest CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

def readCup (n : ℕ) : Cup K n →+* N K n :=
  (group K n).evalH.toRingHom.comp ((Untwist.of K (group K n).H).symm.toRingHom)

omit [IsAlgClosed K] [NeZero n] in
theorem readCup_def (x : Cup K n) :
    readCup K n x = (group K n).evalH (Untwist.val x) := rfl

omit [IsAlgClosed K] in
theorem readCup_injective : Function.Injective (readCup K n) :=
  (G2SL4.evalH_injective_of_reductive (group K n) (reductive K n)).comp
    (Untwist.of K (group K n).H).symm.injective

omit [IsAlgClosed K] [NeZero n] in
theorem readCup_smul (c : K) (x : Cup K n) :
    readCup K n (c • x) = c^2 • readCup K n x := by
  rw [readCup_def,Untwist.val_smul,map_smul,readCup_def]

theorem readCup_act (g : (group K n).Point K) (x : Cup K n) :
    readCup K n ((onCup K n).act g x) = (onN K n).act g (readCup K n x) := by
  change readCup K n (((group K n).cupUntwist (reductive K n).smooth).act g x) = _
  unfold cupUntwist
  rw [AlgebraAction.untwist_act,readCup_def,Untwist.val_of,readCup_def]
  exact (Equivariant.on_act ((group K n).evalH_rational (reductive K n).smooth) g _).symm

variable {s : ℕ} (h : 2*s = n+1)

theorem read_middle : readCup K n (middleLift K h) = minorN K n s := middleLift_eval K h

omit [IsAlgClosed K] in
theorem read_square (x : N K n) : readCup K n (sq K n x) = x^2 :=
  Special.square_eval (reductive K n) _

theorem middle_left (g : (group K n).Point K) (c : K)
    (hc : (group K n).regularL g (coefficient K n s) = c • coefficient K n s) :
    (onCup K n).act g (middleLift K h) = c • middleLift K h := by
  have he (p : (group K n).Point K) : (g⁻¹*p).eval (coefficient K n s) =
      c * p.eval (coefficient K n s) := by
    rw [← regular_apply,← regular_left,hc,map_smul,Pi.smul_apply,smul_eq_mul,regular_apply]
  have hi (p : (group K n).Point K) : (p⁻¹).eval (coefficient K n s) =
      p.eval (coefficient K n s) := by
    rw [Point.inv_eval,coefficient_inv K (by omega : s ≤ n+1),show n+1-s = s by omega]
  have hh : (group K n).conjugation.act g (coefficient K n s) = c^2 • coefficient K n s := by
    apply (group K n).separating_of_smooth (reductive K n).smooth
    intro p
    rw [conjugation_act,← Hom.point_eval,conjugate_at,map_smul,smul_eq_mul,mul_assoc,he,
      ← hi (p*g),mul_inv_rev,he,hi,pow_two,mul_assoc]
  apply readCup_injective K
  rw [readCup_act,readCup_smul,read_middle,← translate_minor K h.le]
  change (onN K n).act g (translateIso K n (minorI K n s)) = _
  rw [translate_equivariant,minorI,Equivariant.on_act ((group K n).involution_equivariant _),
    hh,map_smul,map_smul]
  rfl

end
end PhaseTwo.Manuscript.Special
