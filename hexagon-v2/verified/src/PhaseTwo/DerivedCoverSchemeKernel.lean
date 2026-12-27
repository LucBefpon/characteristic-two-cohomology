import PhaseTwo.DerivedCoverComparison

/-!
# The kernel as a closed subgroup of the scheme center
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open _root_.PhaseTwo.Rep

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {Y : AffineGroup K B} {Z : AffineGroup K C}

namespace SchemeKernel

def equations (π : Y.Hom G) : Y.SubgroupEquations where
  ideal := Ideal.map π.pull G.m
  points R _ _ := (π.point (R := R)).ker
  test _ _ _ z := kernel_point_iff π z

theorem range (π : Y.Hom G) (R : Type) [CommRing R] [Algebra K R] :
    ((equations π).incl.point (R := R)).range = (π.point (R := R)).ker :=
  (equations π).range R

variable {π : Y.Hom G}

theorem central (hπ : CentralIsogeny π) (R : Type) [CommRing R] [Algebra K R] :
    (π.point (R := R)).ker ≤ SchemeCenter.points Y R := by
  intro x hx S _ _ f
  exact hπ.central S _ ((equations π).extend f x hx)

theorem center_embedding (hπ : CentralIsogeny π) :
    ∃! j : (equations π).scheme.Hom (SchemeCenter.equations Y).scheme,
      j.ClosedImmersion ∧ (SchemeCenter.equations Y).incl.comp j = (equations π).incl := by
  let U := equations π
  let V := SchemeCenter.equations Y
  have hm : U.incl.point U.scheme.generic ∈ (V.incl.point (R := U.Coord)).range := by
    rw [V.range]
    exact central hπ _ U.universal
  obtain ⟨j,hj,hu⟩ := V.immersion.factor U.incl hm
  refine ⟨j,⟨?_,hj⟩,fun k hk => hu k hk.2⟩
  intro b
  obtain ⟨y,hy⟩ := U.immersion b
  refine ⟨V.incl.pull y,?_⟩
  change (V.incl.comp j).pull y = b
  rw [hj,hy]

variable (L : Type) [Field L] [Algebra K L]

theorem base_change (π : Y.Hom G) :
    ∃ e : ((equations π).scheme.extendField L).Isomorphism
          (equations (π.scalarExtension L)).scheme,
      (equations (π.scalarExtension L)).incl.comp e.hom = (equations π).incl.scalarExtension L := by
  let U := equations π
  let V := equations (π.scalarExtension L)
  have hr (S : Type) [CommRing S] [Algebra L S] :
      ((U.incl.scalarExtension L).point (R := S)).range = (V.incl.point (R := S)).range := by
    let : Algebra K S := Algebra.compHom S (algebraMap K L)
    let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    apply Subgroup.ext
    intro x
    rw [V.range]
    change _ ↔ (π.scalarExtension L).point x = 1
    rw [← (G.restrictPoint L S).injective.eq_iff,π.scalarExtension_point L,map_one]
    change _ ↔ Y.restrictPoint L S x ∈ (π.point (R := S)).ker
    rw [← range π S]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,(U.incl.scalarExtension_point L y).symm⟩
    rintro ⟨y,hy⟩
    refine ⟨(U.scheme.restrictPoint L S).symm y,(Y.restrictPoint L S).injective ?_⟩
    rw [U.incl.scalarExtension_point L,MulEquiv.apply_symm_apply]
    exact hy
  obtain ⟨u,v,h,_,hl,hr'⟩ := (ABReview.closed_scalar L U.immersion).unique_of_range V.immersion hr
  exact ⟨⟨u,v,hl,hr'⟩,h⟩

open scoped TensorProduct

theorem kernel_coordinates (π : Y.Hom G) :
    Nonempty ((L ⊗[K] isoKernel π) ≃ₐ[L] isoKernel (π.scalarExtension L)) := by
  obtain ⟨e,_⟩ := base_change L π
  exact ⟨e.coordinates.symm⟩

end SchemeKernel
end
end PhaseTwo.DerivedCover

