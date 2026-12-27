import PhaseTwo.UpperFieldBorels
import PhaseTwo.UpperFieldCovariance
import PhaseTwo.UpperFieldValues

/-!
# Literal induction over K from the descended opposite Borel

All test algebras are used, including nonreduced algebras. The
ground-field induced spaces are equal as subspaces of the regular
representation. Ring multiplication is therefore unchanged.
-/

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

/-- Regular functions transforming on the right by the inverse
character of the subgroup scheme. -/
def sections (j : H.Hom G) (χ : H.NaturalCharacter) : Submodule K A where
  carrier := {a | ∀ (S : Type) [CommRing S] [Algebra K S] (x : G.Point S) (y : H.Point S),
    (x * (j.point y)⁻¹).eval a = (χ.hom S y : S) * x.eval a}
  zero_mem' := fun _ _ _ _ _ => by rw [map_zero,map_zero,mul_zero]
  add_mem' ha hb S _ _ x y := by rw [map_add,map_add,ha,hb,mul_add]
  smul_mem' c a ha S _ _ x y := by rw [map_smul,map_smul,ha,mul_smul_comm]

include hs red

def Matches.lower_character (μ : F.P) : (hs.minus red d).scheme.NaturalCharacter :=
  (latticeCharacter K μ).pullback ((hs.lower_pair red d).projection (hs.lower_normal red d))

theorem Matches.lower_character_value (μ : F.P)
    {S : Type} [CommRing S] [Algebra K S] (y : (hs.minus red d).scheme.Point S)
    {t : Fin F.rank → Sˣ} {u : (hs.lower red d).scheme.Point S}
    (e : (asSplit σ).hom S t * (hs.lower red d).incl.point u = (hs.minus red d).incl.point y) :
    (hs.lower_character red d μ).hom S y = ∏ i, t i ^ μ i := by
  let p := hs.lower_pair red d
  change (latticeCharacter K μ).hom S ((p.projection (hs.lower_normal red d)).point y) = _
  rw [asSplit_point] at e
  rw [p.projection_point,p.torus_eq y e,character_param]

theorem Matches.induced (μ : F.P) :
    GroundSection.induced d μ = sections (hs.minus red d).incl (hs.lower_character red d μ) := by
  apply Submodule.ext
  intro a
  rw [section_test hs red d]
  constructor
  · intro h S _ _ x y
    obtain ⟨t,u,he⟩ := (hs.lower_pair red d).factors y
    let z := SplitMap.tuple t.eval
    have ht : (asSplit σ).hom S z = σ.point t :=
      congrArg σ.point (Point.ext (SplitMap.eval_tuple t.eval))
    rw [← ht] at he
    rw [hs.lower_character_value red d μ y he,← he,h]
  intro h S _ _ x t u
  obtain ⟨y,hy⟩ := ((hs.lower_pair red d).ground_image _).mpr
    ⟨(⟨SplitMap.eval K t⟩ : (splitTorus K F.rank).Point S),u,rfl⟩
  have he : (asSplit σ).hom S t * (hs.lower red d).incl.point u =
      (hs.minus red d).incl.point y := hy.symm
  have hv := h S x y
  rw [hs.lower_character_value red d μ y he,← he] at hv
  exact hv

end PhaseTwo.UpperField
