import PhaseTwo.NormalSplitInduced
import PhaseTwo.UpperFieldCharacter

/-! # Covariance of split induction on all ground test algebras -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

open UpperField HeightField
variable [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive) (d : F.Data)

include hs red

theorem covariance (μ : F.P) (a : A) :
    a ∈ induced d μ ↔
    ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R)
      (t : Fin F.rank → Rˣ) (u : (lower hs red d).scheme.Point R),
      (x * ((asSplit σ).hom R t * (lower hs red d).incl.point u)⁻¹).eval a =
        ((∏ i, t i ^ μ i : Rˣ) : R) * x.eval a := by
  rw [laws hs red d,regular_invariance,UpperField.regular_weight]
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

def characterMap (μ : F.P) : (minus hs red d).scheme.NaturalCharacter :=
  (latticeCharacter K μ).pullback ((lower_pair hs red d).projection (lower_normal hs red d))

theorem character_value (μ : F.P)
    {S : Type} [CommRing S] [Algebra K S] (y : (minus hs red d).scheme.Point S)
    {t : Fin F.rank → Sˣ} {u : (lower hs red d).scheme.Point S}
    (e : (asSplit σ).hom S t * (lower hs red d).incl.point u = (minus hs red d).incl.point y) :
    (characterMap hs red d μ).hom S y = ∏ i, t i ^ μ i := by
  let p := lower_pair hs red d
  change (latticeCharacter K μ).hom S ((p.projection (lower_normal hs red d)).point y) = _
  rw [asSplit_point] at e
  rw [p.projection_point,p.torus_eq y e,character_param]

theorem induced_scheme (μ : F.P) :
    induced d μ = UpperField.sections (minus hs red d).incl (characterMap hs red d μ) := by
  apply Submodule.ext
  intro a
  rw [covariance hs red d]
  constructor
  · intro h S _ _ x y
    obtain ⟨t,u,he⟩ := (lower_pair hs red d).factors y
    let z := SplitMap.tuple t.eval
    have ht : (asSplit σ).hom S z = σ.point t :=
      congrArg σ.point (Point.ext (SplitMap.eval_tuple t.eval))
    rw [← ht] at he
    rw [character_value hs red d μ y he,← he,h]
  intro h S _ _ x t u
  obtain ⟨y,hy⟩ := ((lower_pair hs red d).ground_image _).mpr
    ⟨(⟨SplitMap.eval K t⟩ : (splitTorus K F.rank).Point S),u,rfl⟩
  have he : (asSplit σ).hom S t * (lower hs red d).incl.point u =
      (minus hs red d).incl.point y := hy.symm
  have hv := h S x y
  rw [character_value hs red d μ y he,← he] at hv
  exact hv


variable {S : Type} [CommRing S] [Algebra K S]

theorem character_torus (μ : F.P) (t : Fin F.rank → Sˣ) :
    (characterMap hs red d μ).hom S
      ((lower_pair hs red d).sectionMap.point ⟨SplitMap.eval K t⟩) =
      ∏ i, t i ^ μ i := by
  let p := lower_pair hs red d
  change (latticeCharacter K μ).hom S
    ((p.projection (lower_normal hs red d)).point (p.sectionMap.point _)) = _
  rw [p.splits,character_param]


end PhaseTwo.NormalSplit
