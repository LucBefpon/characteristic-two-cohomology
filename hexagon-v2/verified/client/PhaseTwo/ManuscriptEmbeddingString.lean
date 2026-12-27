import PhaseTwo.TraceConstruction
import Extension.FaceData

/-!
# The simple-root strings of the actual splitting section in Lemma 8.1

The highest root-sum section may not have a square root. Apply the
rank-one Gauss formula to the opposite section and use the square
identity only on the product.
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

open CharTwo.Extension.FaceData Polynomial
variable [CharP K 2] [IsAlgClosed K]

omit [CharP K 2] in
theorem reciprocal_affine {P Q : K[X]} (he : ∀ z : Kˣ, P.eval (z : K) ^ 2 =
    (z : K)^2 * Q.eval (↑(z⁻¹) : K)) (t : K) :
    P.eval t = P.eval 0 + t * (P.eval 1 - P.eval 0) := by
  have h (z : Kˣ) : (P^2).eval (z : K) = (↑(z ^ (2:ℤ)) : K) * Q.eval (↑(z⁻¹) : K) := by
    rw [eval_pow,he,zpow_ofNat,Units.val_pow_eq_pow_val]
  have hd : P.natDegree ≤ 1 := by
    by_cases hp : P^2 = 0
    · rw [sq_eq_zero_iff.mp hp,natDegree_zero]
      exact Nat.zero_le _
    have hm := poly_reciprocal_degree hp h
    rw [natDegree_pow] at hm
    omega
  have ev (a : K) : P.eval a = P.coeff 0 + P.coeff 1 * a := by
    rw [eval_eq_sum_range' (show P.natDegree < 2 by omega),Finset.sum_range_succ,
      Finset.sum_range_one,pow_zero,pow_one,mul_one]
  rw [ev,ev,ev]
  ring

omit [CharP K 2] in
theorem value_on_root {a : F.P} (r : d.Root a) (g : G.Point K) (y : A) (t : K) :
    (r.plus.path.eval (G.regularL g⁻¹ y)).eval t = G.regular y (g*r.plus.u t) := by
  rw [← Point.specializeAt_eval,r.plus.path_at,← G.regular_apply,G.regular_left,inv_inv]

theorem affine (sep : G.separating) (hs : p.RootSpaces) (hr : d.NoDouble)
    (ho : d.Opposes) (hi : F.Implements p.n d.w₀.toLinearMap)
    {a : F.P} (ha : a ∈ simpleRoots d.roots) (r : d.Root a)
    {z v : A} (hu : Upper F v) (hw : Eigen F d.rootSum v)
    (hz : z^2 = v * G.regularR p.n v) (t : K) :
    G.regularR (r.plus.u t) z = z + t • (G.regularR (r.plus.u 1) z - z) := by
  let y := G.regularR p.n v
  obtain ⟨hy,hl⟩ := (induced_iff sep).mp (longest_mem hs sep ho hi hu hw)
  have hm : Lattice.pair d.rootSum (d.coroot a) = 2 := pair_sum_roots_simple hs.support hr ha
  have hh : a ∈ d.roots := (mem_simpleRoots.mp ha).1
  apply sep
  intro g
  let P := r.plus.path.eval (G.regularL g⁻¹ z)
  let Q := Polynomial.C (g.eval v) * r.plus.path.eval (G.regularL (g*r.n)⁻¹ y)
  have he (s : Kˣ) : P.eval (s : K)^2 = (s : K)^2 * Q.eval (↑(s⁻¹) : K) := by
    dsimp only [P,Q]
    rw [value_on_root,← Pi.pow_apply,← map_pow,hz,map_mul,Pi.mul_apply,← G.regular_right v,
      hu _ (r.positive _),← G.regular_right,r.gauss_action hh hy hm
        (fun u => hl _ (r.negative u)),map_smul,Pi.smul_apply,smul_eq_mul,eval_mul,
      eval_C,value_on_root,G.regular_right,G.regular_right,G.regular_apply,mul_left_comm]
  have e := reciprocal_affine he t
  dsimp only [P] at e
  rw [value_on_root,value_on_root,value_on_root,r.plus.zero,mul_one,
    ← G.regular_right,← G.regular_right,G.regular_apply,G.regular_apply,G.regular_apply] at e
  rw [map_add,map_smul,map_sub,smul_eq_mul]
  exact e

end
end PhaseTwo.ManuscriptEmbedding
