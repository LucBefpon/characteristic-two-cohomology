import CharTwo.VertexSchemeLattice
import CharTwo.VertexSchemeRadical
import CharTwo.LocalTorusOrder

/-!
# Characters and the unipotent radical over every algebra

All natural characters of a contracted Borel come from the torus.
Their common kernel as a functor is exactly the contracted subgroup.
These arguments apply to either choice of sign.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K A C S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing C] [Algebra K C] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {D : AffineGroup K C}

def NaturalCharacter.pullback (χ : D.NaturalCharacter) (f : G.Hom D) : G.NaturalCharacter where
  hom R _ _ := (χ.hom R).comp f.point
  natural e x := χ.natural e (f.point x)

namespace Torus
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {B : Subgroup (G.Point K)} {r : ℕ} {T : G.Torus r}
    {η : Lattice r} (h : B = T.half η)

theorem rising_character (χ : (Hull.scheme (T.rising η)).NaturalCharacter)
    (u : (Hull.scheme (T.rising η)).Point S) : χ.hom S u = 1 := by
  have he : χ.coordinate = 1 := by
    apply Hull.equality_of_members
    intro x
    let y := Hull.member (T.rising η) x.property
    obtain ⟨n,hn⟩ := T.rising_unipotent x.property
    have hy : y ^ (2^n : ℕ) = 1 := Hull.point_inj (T.rising η)
      (by rw [map_pow,map_one];exact hn)
    have hc : χ.hom K y = 1 := by
      apply Units.ext
      apply iterateFrobenius_inj K 2 n
      rw [iterateFrobenius_def,←Units.val_pow_eq_pow_val,←map_pow,hy,map_one,Units.val_one,map_one]
    rw [map_one,←χ.evaluate]
    exact congrArg Units.val hc
  exact Units.ext ((χ.evaluate u).trans (by rw [he,map_one,Units.val_one]))

theorem borel_characters (χ : (Hull.scheme B).NaturalCharacter) :
    ∃! a : Lattice r, ∀ (S : Type) [CommRing S] [Algebra K S] (b : (Hull.scheme B).Point S),
      χ.hom S b = ∏ i, T.chartEquiv S ((schemeProjection h).point b) i ^ a i := by
  obtain ⟨a,ha,hu⟩ := T.natural_characters (χ.pullback (torusInto h))
  refine ⟨a,?_,fun c hc => hu c ?_⟩
  · intro S _ _ b
    obtain ⟨⟨t,u⟩,rfl⟩ := (schemeProjection_split (S := S) h).surjective b
    have he : χ.hom S ((risingInto h).point u) = 1 :=
      rising_character (χ.pullback (risingInto h)) u
    rw [map_mul,he,mul_one,map_mul,schemeProjection_torus,schemeProjection_rising,mul_one]
    exact ha S t
  intro S _ _ t
  have he := hc S ((torusInto h).point t)
  rw [schemeProjection_torus] at he
  exact he

/-- Intersect the kernels of all characters of B, as subfunctors. -/
theorem common_kernel (b : (Hull.scheme B).Point S) :
    (∃ u : (Hull.scheme (T.rising η)).Point S, (risingInto h).point u = b) ↔
      ∀ χ : (Hull.scheme B).NaturalCharacter, χ.hom S b = 1 := by
  constructor
  · rintro ⟨u,rfl⟩ χ
    exact rising_character (χ.pullback (risingInto h)) u
  intro hk
  apply (schemeProjection_kernel h b).mp
  apply T.chartOn_injective
  rw [map_one]
  funext i
  exact hk ((T.characterCoord_groupLike (chartIndex i)).functorial.pullback (schemeProjection h))

end Torus
end
end CharTwo.AffineGroup
