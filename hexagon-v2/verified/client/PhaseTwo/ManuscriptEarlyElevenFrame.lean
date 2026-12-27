import PhaseTwo.ManuscriptEarlyElevenBasis
import Extension.Rigidity
import PhaseTwo.OrbitFieldMarkedPairInduction

/-! # Transport of pairs of opposite root vectors -/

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

def vectors (r : d.Root a) : G.lie × G.lie := (r.plus.vector,r.minus.vector)

def move (g : G.Point K) (v : G.lie × G.lie) : G.lie × G.lie :=
  (localAd g v.1,localAd g v.2)

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem move_mul (g h : G.Point K) (v : G.lie × G.lie) :
    move (g*h) v = move g (move h v) := by
  simp only [move,localAd_mul]

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem move_twice (r : d.Root a) (v : G.lie × G.lie) : move r.n (move r.n v) = v := by
  rw [← move_mul,Root.n_sq]
  simp [move]

omit [Algebra.FiniteType K A] in
theorem conjugated_vector {g : G.Point K} {w : Module.End ℤ F.P}
    (hw : F.Implements g w) (hg : g*g = 1) (p : F.Parameter a) (h : w a = b) :
    (Parameter.conjBy p g w hw hg h).vector = localAd g p.vector := by
  apply Subtype.ext
  apply Dual.ext
  intro f
  rw [localAd, Hom.tangent_apply, Parameter.vector_apply,Parameter.vector_apply]
  apply congrArg (fun P : Polynomial K => P.coeff 1)
  apply Polynomial.funext
  intro t
  rw [← Point.specializeAt_eval, ← Point.specializeAt_eval, Parameter.path_at, p.path_at]
  change (g * p.u t * g).eval f = ((conjugate g⁻¹).point (p.u t)).eval f
  have hbase : base K g⁻¹ = g⁻¹ := by ext u; exact Algebra.algebraMap_self_apply _
  rw [conjugate_point,hbase,inv_inv,inv_eq_of_mul_eq_one_right hg]

omit [Algebra.FiniteType K A] in
theorem same_n (hs : d.RootSupport) (hd : d.NoDouble) (ha : a ∈ d.roots)
    {r s : d.Root a} (h : vectors r = vectors s) : r.n = s.n := by
  have hp := r.plus.unique s.plus hs hd (positive_signed ha) (congrArg Prod.fst h)
  have hm := r.minus.unique s.minus hs hd (d.signed_neg (positive_signed ha)) (congrArg Prod.snd h)
  rw [r.representative,s.representative,hp,hm]

omit [Algebra.FiniteType K A] in
theorem conjugated_n (hs : d.RootSupport) (hd : d.NoDouble) (hb : b ∈ d.roots)
    {g : G.Point K} {w : Module.End ℤ F.P} (hw : F.Implements g w) (hg : g*g = 1)
    {r : d.Root a} {s : d.Root b} (hab : w a = b)
    (he : move g (vectors r) = vectors s) : g * r.n * g = s.n := by
  have hp := (Parameter.conjBy r.plus g w hw hg hab).unique s.plus hs hd (positive_signed hb)
    ((conjugated_vector hw hg r.plus hab).trans (congrArg Prod.fst he))
  have hn : w (-a) = -b := by rw [map_neg,hab]
  have hm := (Parameter.conjBy r.minus g w hw hg hn).unique s.minus hs hd
    (d.signed_neg (positive_signed hb))
    ((conjugated_vector hw hg r.minus hn).trans (congrArg Prod.snd he))
  rw [r.representative,s.representative,← hp,← hm]
  change g * (r.plus.u 1 * r.minus.u 1 * r.plus.u 1) * g =
    g * r.plus.u 1 * g * (g * r.minus.u 1 * g) * (g * r.plus.u 1 * g)
  have hgg (x : G.Point K) : g * (g * x) = x := by rw [← mul_assoc,hg,one_mul]
  simp only [mul_assoc,hgg]

end
end PhaseTwo.Manuscript.Parabolic
