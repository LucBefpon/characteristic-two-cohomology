import PhaseTwo.ManuscriptEarlySpecialMinorN
import ExtensionA204.ConcreteExamples

/-! # The middle-minor product as an identity in the reduced cone ring -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

variable {s m : ℕ}

theorem compl_card (h : 2*s = m) {a : Finset (Fin m)} (ha : a.card = s) :
    aᶜ.card = s := by
  rw [Finset.card_compl,Fintype.card_fin,ha]
  omega

def mixed (h : 2*s = m) (Y : Matrix (Fin m) (Fin m) R) {a b : Finset (Fin m)}
    (ha : a.card = s) (hb : b.card = s) : R :=
  (Y.submatrix (a.orderEmbOfFin ha) (bᶜ.orderEmbOfFin (compl_card h hb))).det

theorem mixed_map (h : 2*s = m) (Y : Matrix (Fin m) (Fin m) R)
    {a b : Finset (Fin m)} (ha : a.card = s) (hb : b.card = s) (f : R →+* S) :
    f (mixed h Y ha hb) = mixed h (f.mapMatrix Y) ha hb := f.map_det _

theorem mixed_mul [CharP K 2] (h : 2*s = m) (Y : Matrix (Fin m) (Fin m) K)
    (hy : Y * Y = 0) {a b : Finset (Fin m)} (ha : a.card = s) (hb : b.card = s) :
    mixed h Y ha ha * mixed h Y hb hb = mixed h Y ha hb ^ 2 := by
  subst m
  rw [← pow_two] at hy
  exact CharTwo.ExtensionA204.ConcreteExamples.sl2s_middle_minor_mul hy a b ha hb

variable (K) [CharP K 2]
open CharTwo.AstraSprint.Lines CharTwo.PhaseTwo.AC

def middle (h : 2*s = n+1) {a : Finset (I n)} (ha : a.card = s) : N K n :=
  mixed h (Matrix.of (z K n)) ha ha

theorem middle_mul [IsAlgClosed K] [NeZero n] (h : 2*s = n+1)
    {a b : Finset (I n)} (ha : a.card = s) (hb : b.card = s) :
    middle K h ha * middle K h hb = mixed h (Matrix.of (z K n)) ha hb ^ 2 := by
  apply cone_ext
  intro x
  have he : (coneEval x.val x.property).toRingHom.mapMatrix (Matrix.of (z K n)) =
      tangent K n x.val := by
    ext i j
    exact z_eval K n x.val x.property i j
  have hm (a b : Finset (I n)) (ha : a.card = s) (hb : b.card = s) :
      coneEval x.val x.property (mixed h (Matrix.of (z K n)) ha hb) =
        mixed h (tangent K n x.val) ha hb :=
    (mixed_map h _ _ _ (coneEval x.val x.property).toRingHom).trans (by rw [he])
  rw [map_mul,map_pow,middle,middle,hm,hm,hm]
  exact mixed_mul h _ (matrix_square K x) ha hb

end
end PhaseTwo.Manuscript.Special
