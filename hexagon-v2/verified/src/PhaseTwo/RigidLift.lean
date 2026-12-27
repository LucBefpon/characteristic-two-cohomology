import PhaseTwo.RigidTangent
import Extension.Splitting
import CharTwo.VertexOrbitRankDifferential

/-!
# Equivariant derivations as infinitesimal right translations

The lifted vector field agrees everywhere with the derivation by left equivariance.
Conjugating the vector by a stabilizer point preserves the induced field. Conjugating
by the inverse cascade cocharacter multiplies it by the weight of the degree shift.
-/

namespace PhaseTwo.Rigid

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open CharTwo.Extension.Splitting CharTwo.Extension.ConstantRees CharTwo.Extension.FixedVector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {red : G.Reductive}
    {w v X : G.lie} {hx : G.rsq X = 0}
    {D : G.FirstExt →ₗ[K] G.FirstExt}

abbrev atX (red : G.Reductive) {X : G.lie} (hx : G.rsq X = 0) : G.FirstExt →+* A :=
  root (G.coneAction red.smooth) (coneEval X hx) red.extEvaluation.toAlgHom red.smooth

def Lifts (red : G.Reductive) {X : G.lie} (hx : G.rsq X = 0)
    (D : G.FirstExt →ₗ[K] G.FirstExt) (v : G.lie) : Prop :=
  ∀ x, Cartier.field G v (atX red hx x) = atX red hx (D x)

theorem atX_left (red : G.Reductive) (hx : G.rsq X = 0) (g : G.Point K) (x : G.FirstExt) :
    atX red hx (G.extAction.act g x) = G.regularL g (atX red hx x) := by
  let := G.coordinate_char
  let := red.domain
  apply frobenius_inj A 2
  change (atX red hx _) ^ 2 = Arc.leftPull g (atX red hx x) ^ 2
  rw [← map_pow (Arc.leftPull g)]
  unfold atX
  rw [root_sq,root_sq,pullOrbit_ext_act]
  rfl

theorem atX_right (red : G.Reductive) (hx : G.rsq X = 0) {g : G.Point K}
    (hg : localAd g X = X) (x : G.FirstExt) :
    G.regularR g (atX red hx x) = atX red hx x :=
  (G.coneAction red.smooth).orbitRoot_invariant (coneEval X hx)
    red.extEvaluation.toAlgHom red.smooth (Untwist.of K G.FirstExt x) g
    ((mem_cone_stabilizer_iff red.smooth hx g).mpr hg)

variable {n : G.Point K} {hn : n^2 = 1} (o : d.OrbitOnExt red n hn X hx)

include o in
theorem atX_degree (q : ℕ) (x : G.FirstExt) (hxq : x ∈ G.FirstExtq q) (z : Kˣ) :
    G.regularR (F.T.τ (cocharacter d.η z))⁻¹ (atX red hx x) =
      (z : K)^q • atX red hx x := by
  have he := ((o.degree q _).mp ⟨x,hxq,rfl⟩).2
  apply G.separating_of_smooth red.smooth
  intro g
  rw [← G.regular_apply,G.regular_right,map_smul,smul_eq_mul,G.regular_apply]
  apply frobenius_inj K 2
  change _ ^ 2 = ((z : K)^q * _) ^ 2
  rw [mul_pow,← map_pow,← map_pow g.eval,← pow_mul, Nat.mul_comm q 2]
  unfold atX
  rw [root_sq]
  exact he g z

include o in
theorem exists_lift (D : G.FirstExt →ₗ[K] G.FirstExt)
    (hD : ∀ x y, D (x*y) = D x * y + x * D y)
    (he : ∀ (u : G.Dual) x, G.extAction.rep.action u (D x) = D (G.extAction.rep.action u x)) :
    ∃ v : G.lie, Lifts red hx D v := by
  let := red.domain
  obtain ⟨v,hv⟩ := derivation_lift red.smooth o.lie D hD
  refine ⟨v, fun x => ?_⟩
  apply G.separating_of_smooth red.smooth
  intro g
  have ha (y : G.FirstExt) : G.extAction.act g⁻¹ (D y) = D (G.extAction.act g⁻¹ y) :=
    by
      rw [← act_rep, ← act_rep]
      exact he (G.pointDual g⁻¹) y
  rw [← G.regular_apply, Cartier.value (G.separating_of_smooth red.smooth),
    ← atX_left, show v.val.lin (atX red hx (G.extAction.act g⁻¹ x)) =
      G.ε (atX red hx (D (G.extAction.act g⁻¹ x))) from hv _, ← ha, atX_left]
  change G.regular (G.regularL g⁻¹ (atX red hx (D x))) 1 = _
  rw [G.regular_left, inv_inv, mul_one]
  rfl

theorem Lifts.stabilizer (hv : Lifts red hx D v) {g : G.Point K}
    (hg : localAd g X = X) : Lifts red hx D (localAd g v) := by
  intro x
  rw [← atX_right red hx hg x, ← Cartier.conjugate, hv x, atX_right red hx hg]

include o in
theorem Lifts.scales (hv : Lifts red hx D v)
    {m : ℕ} (hdegree : ∀ q x, x ∈ G.FirstExtq q → D x ∈ G.FirstExtq (q + m))
    (z : Kˣ) (x : G.FirstExt) :
    Cartier.field G (localAd (F.T.τ (cocharacter d.η z))⁻¹ v) (atX red hx x) =
      (z : K)^m • atX red hx (D x) := by
  have hp (q : ℕ) (y : G.FirstExt) (hy : y ∈ G.FirstExtq q) :
      Cartier.field G (localAd (F.T.τ (cocharacter d.η z))⁻¹ v) (atX red hx y) =
        (z : K)^m • atX red hx (D y) := by
    apply smul_right_injective A (pow_ne_zero q (Units.ne_zero z))
    dsimp only
    rw [← map_smul (Cartier.field G _), ← atX_degree o q y hy, ← Cartier.conjugate, hv y,
      atX_degree o _ _ (hdegree q y hy),pow_add,mul_smul]
  obtain ⟨S,hS⟩ := extInternal_decompose_nat x
  rw [← hS,map_sum,map_sum,map_sum,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => hp _ _ (extInternal_proj_mem_FirstExtq q x)

include o in
theorem Lifts.bracket_eq (hv : Lifts red hx D v) (hw : Lifts red hx D w) :
    G.model.ad X v = G.model.ad X w := by
  let Y := G.coneAction red.smooth
  let y := coneEval X hx
  have he (a : A) (ha : a ∈ G.rightInvariants (Y.stabilizer y)) :
      v.val.lin a = w.val.lin a := by
    obtain ⟨x,rfl⟩ := root_all red.smooth o.lie a ha
    have h := congrArg (fun b => G.regular b 1) ((hv x).trans (hw x).symm)
    simp only [Cartier.value (G.separating_of_smooth red.smooth), inv_one, map_one,
      one_apply_eq_self] at h
    exact h
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ← coneDifferential_ker red.smooth X hx,
    LinearMap.mem_ker]
  apply LinearMap.ext
  intro b
  rw [map_sub,LinearMap.sub_apply,orbitDifferential_inverse,orbitDifferential_inverse,
    Cartier.tangent_inv,Cartier.tangent_inv,LinearMap.zero_apply]
  exact sub_eq_zero.mpr (he _ (Y.orbitAt_invariant y b))

include o in
theorem Lifts.bracket_fixed (hv : Lifts red hx D v) (g : G.Point K) (hg : localAd g X = X) :
    localAd g (G.model.ad X v) = G.model.ad X v := by
  rw [Extension.FixedVector.localAd_ad, hg]
  exact Lifts.bracket_eq o (hv.stabilizer hg) hv

end
end PhaseTwo.Rigid

