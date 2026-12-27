import PhaseTwo.KernelFieldScalar
import PhaseTwo.KernelFieldDerivation

/-! # The kernel test on an entire canonical line, over arbitrary algebras -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

section
variable {K A L R S : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra L S] [Algebra K S] [IsScalarTower K L S]
    (i : R →ₐ[K] S)

theorem fixed_descend (hi : Function.Injective i)
    (v : A →ₗ[K] R) {w : G.Point R} {g : (G.extendField L).Point S}
    (he : G.restrictPoint L S g = Point.extend i w)
    (hf : (G.extendField L).adj g⁻¹ (liftVector L i v) = liftVector L i v) :
    G.adj w⁻¹ v = v := by
  apply LinearMap.ext
  intro a
  apply hi
  have e := LinearMap.congr_fun hf (1 ⊗ₜ[K] a)
  rw [G.restrict_adj L _ (liftVector_apply L i v),map_inv,he,← map_inv,
    ← G.adj_extend,liftVector_apply] at e
  exact e
end

open CharTwo.AstraSprint Polynomial
open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (x : Null G) {φ : (additiveLine K).Hom G}
    (hφ : Canonical red x φ)

def LineTest (x : Null G) (φ : (additiveLine K).Hom G) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (p : (additiveLine K).Point R) (v : A →ₗ[K] R),
    DerivesAt (1 : G.Point R) v → DLine.CommutesWith x.val v → G.adj (φ.point p)⁻¹ v = v

include hφ

theorem line_compare {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [Algebra L S] [IsScalarTower K L S] (i : R →ₐ[K] S) (t : R) :
    G.restrictPoint L S
      ((DLine.curve (red.extendField L) (extendNull red L x)).point (linePoint L (i t))) =
        Point.extend i (φ.point (linePoint K t)) := by
  have hc : Canonical (red.extendField L) (extendNull red L x)
      (DLine.curve (red.extendField L) (extendNull red L x)) :=
    (canonical_closed_iff _ _ _).mpr (DLine.at_scalar _ _)
  exact (specialize_over (compare_pull red x L hc hφ) (i t)).symm.trans
    (specialize_natural φ.pull t i).symm

theorem line_test : Fixes x (value φ 1) ↔ LineTest x φ := by
  constructor
  · intro h R _ _ p v hv hh
    let L := AlgebraicClosure K
    let i : R →ₐ[K] L ⊗[K] R := Algebra.TensorProduct.includeRight
    have hp := (pair_extend L red x _).mpr (value_one red x hφ)
    have hf := (fixes_closed _ _ _ hp).mp ((fixes_extend L red x _).mpr h)
    have hu := (DLine.acts_on_tests _ _).mp hf
    rw [← linePoint_eval p]
    apply fixed_descend i (Scalar.Extends.original K L R).injective v
      (line_compare red x hφ (L := L) i (p.eval X))
    apply hu _ _ _ (liftVector_derives L i hv)
    rw [vector_null]
    exact liftVector_commutes L i hh
  intro h v hv
  have he := h K (linePoint K 1) v.val.lin v.property ((DLine.field_bracket x.val v).mpr hv)
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [localAd_lin]
  exact LinearMap.congr_fun he a

theorem scalar_line_test {t : K} (ht : t ≠ 0) :
    Fixes x (value φ t) ↔ LineTest x φ :=
  (value_test red x hφ ht).trans (line_test red x hφ)

end
end PhaseTwo.KernelField
