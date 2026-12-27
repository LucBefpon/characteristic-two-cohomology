import EvePairMarked
import JointEightExtension
import JointEightTranslations

/-!
# One universal comparison at a fixed marked splitting

Keep the source operator selected before any targets. The pair supplies
the missing square for the original open immersion. The conclusion singles
out one extension among all module arrows and proves it splits Frobenius.
-/
namespace EvePair
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen JointEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 175000

variable {K A R S Y D : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} {C : R →+ R} {H : Further X}
    {Z : G.AlgebraAction S} {z : S →ₐ[K] K} {n : ℕ}
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] [∀ y, IsIntegrallyClosed (P.stalk y)]

theorem marked_extension (q : QuotientConclusion Z z X j n) (base : Base.Splits d X C)
    (m : SourceAndTargets red d X j C H) (b : Binary P (Spec K A) M) (a : LRS.Hom M P)
    (i : LRS.Hom (openSpec K (zariski (charts j))) P)
    (aff : AffineOpens P) (sep : Separated P) (hi : i.IsOpenImmersion)
    (e : let F := i.comp (asMap (⟨j,mark_cover q⟩ : Test K (charts j) A))
         let x := representative G
         let g := actor G
         a.comp (b.pair (F.comp (Spec.map x.eval)) (Spec.map g.eval)) =
           F.comp (Spec.map (g⁻¹ * x).eval)) :
    ∃ ψ : (absoluteSpace P).FromFrob,
      (∀ φ, Along (arrow i) (marked m) φ ↔ φ = ψ) ∧
      Space.unit (absoluteSpace P).absolute ≫ ψ = 𝟙 (absoluteSpace P).structureModule := by
  have he := (at_mark q b a i).mpr e
  let := m.choose
  let h := aff.locally
  let g := h.generic
  let c := g.cover h
  let := local_of_cover c.charts c.cover
  obtain ⟨al,tw,fr,o,α,ψ,_,_,_,hall⟩ := at_embedding base m aff sep hi he
  have t := hall (FractionRing R)
  exact ⟨actual g ψ,extension_iff g h m (FractionRing R) i t,
    (actual_canonical g h α t.canonical).retract⟩

#print axioms marked_extension

end
end EvePair
