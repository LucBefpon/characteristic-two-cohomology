import PhaseTwo.OrbitFieldChainSmooth

/-! # The twist of the reduced stabilizer, reduced once again over the ground field -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit


theorem subgroup_ext {U V : G.SubgroupEquations} (e : U.ideal = V.ideal) : U = V := by
  have ep : U.points = V.points := by
    funext S _ _
    apply Subgroup.ext
    intro x
    rw [U.test,V.test,e]
  cases U
  cases V
  cases e
  cases ep
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] {X : G.AlgebraAction B} {p : B →ₐ[K] K}
    (h : IntegralImage X p)
include h

theorem IntegralImage.prime : (twistSubgroup X p).ideal.IsPrime := by
  let := image_finite X p
  exact (Ideal.Quotient.isDomain_iff_prime _).mp
    (Smooth.domain (G := (twistSubgroup X p).scheme) h.smooth h.connected)

theorem IntegralImage.reduced_image :
    (twistSubgroup X p).ideal =
      (X.schemeStabilizer p).ideal.radical.comap G.relativeFrobenius.pull.toRingHom := by
  rw [Ideal.comap_radical,← twist_ideal,h.prime.isRadical.radical]

theorem IntegralImage.reduced_twist (ht : HeightOne (X.schemeStabilizer p).ideal) :
    (twistSubgroup X p).ideal = (radicalTwist X p).radical := by
  refine le_antisymm (fun _ ha => ⟨2,twist_square ha⟩) ?_
  exact (Ideal.radical_mono (radicalTwist_le ht)).trans h.prime.isRadical.radical.le

theorem IntegralImage.same {C : Type} [CommRing C] [Algebra K C]
    {Y : G.AlgebraAction C} {q : C →ₐ[K] K}
    (k : IntegralImage Y q)
    (e : (X.schemeStabilizer p).ideal.radical = (Y.schemeStabilizer q).ideal.radical) :
    twistSubgroup X p = twistSubgroup Y q := by
  apply subgroup_ext
  rw [h.reduced_image,k.reduced_image,e]

end
end PhaseTwo.OrbitFieldChain
