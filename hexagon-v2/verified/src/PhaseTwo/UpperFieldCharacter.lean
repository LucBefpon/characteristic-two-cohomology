import PhaseTwo.UpperFieldInduction
import PhaseTwo.UpperFieldTorusMaximal
import PhaseTwo.UpperFieldPairKernel

/-! # Borel characters and the common-kernel description of the upper invariants -/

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
variable {S R : Type} [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]

include hs red

theorem Matches.character_torus (μ : F.P) (t : Fin F.rank → Sˣ) :
    (hs.lower_character red d μ).hom S
      ((hs.lower_pair red d).sectionMap.point ⟨SplitMap.eval K t⟩) =
      ∏ i, t i ^ μ i := by
  let p := hs.lower_pair red d
  change (latticeCharacter K μ).hom S
    ((p.projection (hs.lower_normal red d)).point (p.sectionMap.point _)) = _
  rw [p.splits,character_param]

theorem Matches.character_unique (μ : F.P) (χ : (hs.minus red d).scheme.NaturalCharacter)
    (h : ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin F.rank → Sˣ),
      χ.hom S ((hs.lower_pair red d).sectionMap.point ⟨SplitMap.eval K t⟩) = ∏ i, t i ^ μ i)
    (y : (hs.minus red d).scheme.Point S) :
    χ.hom S y = (hs.lower_character red d μ).hom S y := by
  let p := hs.lower_pair red d
  have e := p.character_factors (hs.lower_maximal red d).fixed (hs.lower_normal red d) χ y
  let z := (p.projection (hs.lower_normal red d)).point y
  have hz : (⟨SplitMap.eval K (SplitMap.tuple z.eval)⟩ : (splitTorus K F.rank).Point S) = z :=
    Point.ext (SplitMap.eval_tuple _)
  refine e.trans ?_
  change χ.hom S (p.sectionMap.point z) = (latticeCharacter K μ).hom S z
  rw [← hz,character_param]
  exact h S _

theorem Matches.common_kernel (y : (hs.plus red d).scheme.Point S) :
    y ∈ ((hs.upper_pair red d).injection.point (R := S)).range ↔
      ∀ χ : (hs.plus red d).scheme.NaturalCharacter, χ.hom S y = 1 :=
  (hs.upper_pair red d).common_kernel (hs.ground_maximal red d).fixed (hs.upper_normal red d) y

theorem Matches.upper_fixed (X : G.frobeniusTwist.AlgebraAction R) (x : R) :
    x ∈ (hs.subgroup red d).incl.invariants X ↔
    ∀ (S : Type) [CommRing S] [Algebra K S] (p : R →ₐ[K] S) (y : (hs.plus red d).scheme.Point S),
      (∀ χ : (hs.plus red d).scheme.NaturalCharacter, χ.hom S y = 1) →
        X.point p ((hs.plus red d).incl.point y) x = p x := by
  constructor
  · intro h S _ _ p y hy
    obtain ⟨u,rfl⟩ := (hs.common_kernel red d y).mpr hy
    rw [(hs.upper_pair red d).injection_at]
    exact h S p u
  intro h S _ _ p u
  have he := h S p ((hs.upper_pair red d).injection.point u)
    ((hs.common_kernel red d _).mp ⟨u,rfl⟩)
  rw [(hs.upper_pair red d).injection_at] at he
  exact he

end PhaseTwo.UpperField
