import IndBUniversal
import IndBChartCover

/-!
Both projections are actual coequalizers into arbitrary affine Zariski
sheaves. Only invariance of a map on representatives is tested.
-/
noncomputable section
namespace IndB.Cell.Atlas
open CharTwo CharTwo.AffineGroup Principal
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {G : AffineGroup K A} {U : AffineGroup K C} {D : AffineGroup K B}
  {i : U.Hom G} {j : D.Hom G} {hj : j.ClosedImmersion}
  (L : Atlas i hj)

include L in
theorem flag_lifts : (cosets hj).Locally := by
  intro S _ _ q
  obtain ⟨s,hs,h⟩ := L.refine q
  refine ⟨s,hs,?_⟩
  intro r
  obtain ⟨t,u,he⟩ := h r
  exact ⟨liftPoint i t.val u,(q.has_iff _ _).mpr he⟩

include L in
theorem line_lifts (χ : D.NaturalCharacter) : (bundle hj χ).Locally := by
  intro S _ _ z
  obtain ⟨s,hs,h⟩ := L.refine (π hj χ z)
  refine ⟨s,hs,?_⟩
  intro r
  obtain ⟨t,u,he⟩ := h r
  rw [π_res] at he
  obtain ⟨a,ha,_⟩ := trivialize hj χ (liftPoint i t.val u) _ he
  exact ⟨(liftPoint i t.val u,a),(z.has_iff _ _).mpr ha⟩

end IndB.Cell.Atlas

namespace IndB.Borel
open CharTwo CharTwo.AffineGroup
universe u
variable {K A R : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing R] [Algebra K R] {G : AffineGroup K A} {F : G.Flag}
  (d : F.Data) (red : G.Reductive) (a : F.P) {X : Zariski.{u} K}

include d red in
theorem flag_universal (m : (cosets (closed F)).Before X R) :
    (∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S)
      (g : G.Point S) (b : (Hull.scheme F.minus).Point S),
      m.app f g = m.app f (g * ((Hull.incl F.minus).point b)⁻¹)) ↔
    ∃! z : (cosets (closed F)).After X R,
      ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (g : G.Point S),
        z.app f (flag (closed F) g) = m.app f g := by
  change _ ↔ ∃! z, m.Factors z
  rw [←Presentation.universal m (charts d red).flag_lifts]
  constructor
  · rintro h S _ _ f g _ ⟨b,rfl⟩
    exact h f g b
  exact fun h _ _ _ f g b => h f ⟨b,rfl⟩

theorem line_universal (m : (bundle (closed F) (d.lowerCharacter red a)).Before X R) :
    (∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S)
      (g : G.Point S) (b : (Hull.scheme F.minus).Point S) (r : S),
      m.app f (g,r) = m.app f (g * ((Hull.incl F.minus).point b)⁻¹,
        ((d.lowerCharacter red a).hom S b : S) * r)) ↔
      ∃! z, m.Factors z := by
  rw [←Presentation.universal m ((charts d red).line_lifts _)]
  constructor
  · rintro h S _ _ f ⟨g,r⟩ ⟨g',r'⟩ ⟨b,hg,hr⟩
    change g' = _ at hg
    change r' = _ at hr
    subst g' r'
    exact h f g b r
  exact fun h _ _ _ f g b r => h f ⟨b,rfl,rfl⟩

#print axioms flag_universal
#print axioms line_universal
end IndB.Borel
