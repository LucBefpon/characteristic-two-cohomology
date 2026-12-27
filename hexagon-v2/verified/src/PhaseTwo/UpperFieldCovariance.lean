import PhaseTwo.UpperFieldSection
import PhaseTwo.UpperFieldParam

/-! # Ground covariance of sections on every test algebra -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField GroundSection
variable {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)
variable {R : Type} [CommRing R] [Algebra K R]

omit [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] in
theorem regular_invariance {v : H.Hom G} (a : A) :
    a ∈ v.invariants G.rightRegular ↔
    ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R) (u : H.Point R),
      (x * (v.point u)⁻¹).eval a = x.eval a := by
  constructor
  · intro h S _ _ x u
    rw [← map_inv]
    exact h S x.eval u⁻¹
  intro h S _ _ p u
  have he := h S ⟨p⟩ u⁻¹
  rw [map_inv,inv_inv] at he
  exact he

omit [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] in
theorem regular_weight (σ : (splitTorus K r).Hom G) (μ : Lattice r) (a : A) :
    Weight σ G.rightRegular (-μ) a ↔
    ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R) (t : Fin r → Rˣ),
      (x * ((asSplit σ).hom R t)⁻¹).eval a = ((∏ i, t i ^ μ i : Rˣ) : R) * x.eval a := by
  rw [weight_test]
  constructor
  · intro h S _ _ x t
    rw [← map_inv,asSplit_point]
    have e := h S x.eval t⁻¹
    simp only [Pi.inv_apply,Pi.neg_apply,inv_zpow,zpow_neg,inv_inv] at e
    rw [mul_comm]
    exact e
  intro h S _ _ p t
  have e := h S ⟨p⟩ t⁻¹
  rw [map_inv,inv_inv,asSplit_point,mul_comm] at e
  simp only [Pi.inv_apply,inv_zpow] at e
  simp only [Pi.neg_apply,zpow_neg]
  exact e

include hs red in
theorem section_test (μ : F.P) (a : Relative.Twist K A) :
    a ∈ induced d μ ↔
    ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.frobeniusTwist.Point R)
      (t : Fin F.rank → Rˣ) (u : (hs.lower red d).scheme.Point R),
      (x * ((asSplit σ).hom R t * (hs.lower red d).incl.point u)⁻¹).eval a =
        ((∏ i, t i ^ μ i : Rˣ) : R) * x.eval a := by
  rw [section_laws hs red d,regular_invariance,regular_weight]
  constructor
  · rintro ⟨hu,ht⟩ S _ _ x t u
    rw [mul_inv_rev,← mul_assoc,ht,hu]
  intro h
  constructor
  · intro S _ _ x u
    have e := h S x 1 u
    simpa only [map_one,one_mul,Pi.one_apply,one_zpow,Finset.prod_const_one,
      Units.val_one] using e
  intro S _ _ x t
  simpa only [map_one,mul_one] using h S x t 1

end PhaseTwo.UpperField
