import PhaseTwo.UpperFieldPairCharacter

/-! # Splitting, common character kernel and uniqueness of the Borel character -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
open Algebra.TensorProduct
variable {S : Type} [CommRing S] [Algebra K S]
    {L : Type} [Field L] [Algebra K L]
    {E : Subgroup ((G.extendField L).Point L)}
    (p : Decomposes (f.scalarExtension L) (v.scalarExtension L) E)

def Decomposes.sectionMap : D.Hom p.subgroup.scheme :=
  (p.subgroup.immersion.factor f (p.left C ⟨D.generic,rfl⟩)).choose

theorem Decomposes.section_eq : p.subgroup.incl.comp p.sectionMap = f :=
  (p.subgroup.immersion.factor f (p.left C ⟨D.generic,rfl⟩)).choose_spec.1

theorem Decomposes.section_at (x : D.Point S) :
    p.subgroup.incl.point (p.sectionMap.point x) = f.point x :=
  congrArg (fun g : D.Hom G => g.point x) p.section_eq

theorem Decomposes.splits (hn : Normalizes f v) (x : D.Point S) :
    (p.projection hn).point (p.sectionMap.point x) = x := by
  rw [p.projection_point]
  exact p.torus_eq _ (u := 1) (by rw [map_one,mul_one,p.section_at])

theorem Decomposes.bijective :
    Function.Bijective (fun z : D.Point S × H.Point S =>
      p.sectionMap.point z.1 * p.injection.point z.2) := by
  constructor
  · rintro ⟨x,u⟩ ⟨y,w⟩ h
    have e := congrArg p.subgroup.incl.point h
    simp only [map_mul,p.section_at,p.injection_at] at e
    have ht := p.ground_unique x y u w e
    exact Prod.ext ht.1 ht.2
  intro y
  refine ⟨(p.torus y,p.radical y),p.subgroup.immersion.injective ?_⟩
  rw [map_mul,p.section_at,p.injection_at,p.formula]

theorem Decomposes.character_factors (hu : H.FixedVectors) (hn : Normalizes f v)
    (χ : p.subgroup.scheme.NaturalCharacter) (x : p.subgroup.scheme.Point S) :
    χ.hom S x = χ.hom S (p.sectionMap.point ((p.projection hn).point x)) := by
  have e : p.sectionMap.point (p.torus x) * p.injection.point (p.radical x) = x := by
    apply p.subgroup.immersion.injective
    rw [map_mul,p.section_at,p.injection_at,p.formula]
  have h : χ.hom S (p.injection.point (p.radical x)) = 1 :=
    hu.character (χ.pullback p.injection) _
  rw [p.projection_point]
  exact (congrArg (χ.hom S) e.symm).trans (by rw [map_mul,h,mul_one])

variable {r : ℕ} {σ : (splitTorus K r).Hom G}
    (q : Decomposes (σ.scalarExtension L) (v.scalarExtension L) E)

theorem Decomposes.common_kernel (hu : H.FixedVectors) (hn : Normalizes σ v)
    (x : q.subgroup.scheme.Point S) :
    x ∈ (q.injection.point (R := S)).range ↔
      ∀ χ : q.subgroup.scheme.NaturalCharacter, χ.hom S x = 1 := by
  constructor
  · rintro ⟨u,rfl⟩ χ
    exact hu.character (χ.pullback q.injection) u
  intro h
  rw [← q.kernel_projection hn,MonoidHom.mem_ker]
  apply ((torusCoordinates K r).points S).injective
  refine Eq.trans ?_ (map_one ((torusCoordinates K r).points S)).symm
  exact funext fun i => h ((component K i).pullback (q.projection hn))

end PhaseTwo.UpperField
