import PhaseTwo.OrbitFieldChainImageBase
import CharTwo.CentralInvariants

/-! # The relative Frobenius image is the twist of a geometrically reduced stabilizer -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable [CharP K 2] {X : G.AlgebraAction B} {p : B →ₐ[K] K}
open Scalar Relative


/-- Scalar extension of the reduced *subscheme* along Frobenius. -/
abbrev radicalTwist (X : G.AlgebraAction B) (p : B →ₐ[K] K) : Ideal (Twist K A) :=
  (X.schemeStabilizer p).ideal.radical.map (incl K (Scalars K) A)

theorem radicalTwist_le (h : HeightOne (X.schemeStabilizer p).ideal) :
    radicalTwist X p ≤ (twistSubgroup X p).ideal := by
  rw [twist_ideal]
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change G.relativeFrobenius.pull (gen K A a) ∈ (X.schemeStabilizer p).ideal
  rw [G.relativeFrobenius_gen]
  exact h a ha

theorem twist_square {a : Twist K A} (ha : a ∈ (twistSubgroup X p).ideal) :
    a^2 ∈ radicalTwist X p := by
  rw [twist_ideal] at ha
  rw [← gen_square]
  exact Ideal.mem_map_of_mem (incl K (Scalars K) A)
    (Ideal.le_radical (show G.relativeFrobenius.pull a ∈ (X.schemeStabilizer p).ideal from ha))

variable [Algebra.FiniteType K A]

theorem reduced_twist (hg : Geometric X p) :
    IsReduced ((Twist K A) ⧸ radicalTwist X p) := by
  let := CharTwo.Geometric.reduced_tensor (R := Scalars K) hg
  let e := ((Extends.original K (Scalars K) A).quotient_map (X.schemeStabilizer p).ideal.radical).equiv
  exact isReduced_of_injective e.symm e.symm.injective

theorem twist_eq (h : HeightOne (X.schemeStabilizer p).ideal) (hg : Geometric X p) :
    radicalTwist X p = (twistSubgroup X p).ideal := by
  refine le_antisymm (radicalTwist_le h) ?_
  let := reduced_twist hg
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsNilpotent.eq_zero
  exact ⟨2,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact twist_square ha⟩

omit [Algebra.FiniteType K A] in
theorem twist_kernel {H : AffineGroup K B} (f : H.Hom G) :
    imageIdeal f.frobeniusTwist = (imageIdeal f).map (incl K (Scalars K) A) :=
  (imageIdeal_scalar (Scalars K) f).symm

omit [Algebra.FiniteType K A] in
theorem twist_closed {H : AffineGroup K B} {f : H.Hom G} (hf : f.ClosedImmersion) :
    f.frobeniusTwist.ClosedImmersion := ABReview.closed_scalar (Scalars K) hf

theorem twist_iso (h : HeightOne (X.schemeStabilizer p).ideal) (hg : Geometric X p) :
    ∃ e : (reduction (X.schemeStabilizer p) hg).scheme.frobeniusTwist.Isomorphism
        (twistSubgroup X p).scheme,
      (twistSubgroup X p).incl.comp e.hom =
        (reduction (X.schemeStabilizer p) hg).incl.frobeniusTwist := by
  apply closed_iso (twist_closed (reduction (X.schemeStabilizer p) hg).immersion)
    (twistSubgroup X p).immersion
  rw [twist_kernel,show imageIdeal (reduction (X.schemeStabilizer p) hg).incl =
    (X.schemeStabilizer p).ideal.radical from reduction_kernel _ hg,
    show imageIdeal (twistSubgroup X p).incl = (twistSubgroup X p).ideal from
      (twistSubgroup X p).kernel]
  exact twist_eq h hg

end
end PhaseTwo.OrbitFieldChain
