import PhaseTwo.DerivedCoverUniversal

/-!
# The scheme center and change of field
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

namespace SchemeCenter

theorem image_center {M N : Type} [Group M] [Group N] (e : M ≃* N) {x : M}
    (hx : x ∈ Subgroup.center M) : e x ∈ Subgroup.center N := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hx]

variable (L : Type) [Field L] [Algebra K L]

theorem restrict_iff {S : Type} [CommRing S] [Algebra L S] [Algebra K S]
    [IsScalarTower K L S] (x : (G.extendField L).Point S) :
    x ∈ points (G.extendField L) S ↔ G.restrictPoint L S x ∈ points G S := by
  constructor
  · intro h R _ _ f
    let : Algebra L R := (f.toRingHom.comp (algebraMap L S)).toAlgebra
    let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun c =>
      (f.commutes c).symm.trans (congrArg f (IsScalarTower.algebraMap_apply K L S c))
    let u : S →ₐ[L] R := { f.toRingHom with commutes' := fun _ => rfl }
    exact image_center (G.restrictPoint L R) (h R u)
  intro h R _ _ f
  let : Algebra K R := Algebra.compHom R (algebraMap K L)
  let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx := h R (f.restrictScalars K)
  rw [← G.restrictPoint_natural] at hx
  simpa only [MulEquiv.symm_apply_apply] using image_center (G.restrictPoint L R).symm hx

theorem base_change (G : AffineGroup K A) :
    ∃ e : ((equations G).scheme.extendField L).Isomorphism (equations (G.extendField L)).scheme,
      (equations (G.extendField L)).incl.comp e.hom = (equations G).incl.scalarExtension L := by
  let U := equations G
  let V := equations (G.extendField L)
  have hr (S : Type) [CommRing S] [Algebra L S] :
      ((U.incl.scalarExtension L).point (R := S)).range = (V.incl.point (R := S)).range := by
    let : Algebra K S := Algebra.compHom S (algebraMap K L)
    let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    apply Subgroup.ext
    intro x
    rw [V.range]
    change _ ↔ x ∈ points (G.extendField L) S
    rw [restrict_iff,← range]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,(U.incl.scalarExtension_point L y).symm⟩
    rintro ⟨y,hy⟩
    refine ⟨(U.scheme.restrictPoint L S).symm y,(G.restrictPoint L S).injective ?_⟩
    rw [U.incl.scalarExtension_point L,MulEquiv.apply_symm_apply]
    exact hy
  obtain ⟨u,v,h,_,hl,hr'⟩ := (ABReview.closed_scalar L U.immersion).unique_of_range V.immersion hr
  exact ⟨⟨u,v,hl,hr'⟩,h⟩

theorem finite_descend (h : Module.Finite L (equations (G.extendField L)).Coord) :
    Module.Finite K (equations G).Coord := by
  obtain ⟨e,_⟩ := base_change L G
  exact Rep.finite_descend (OrbitOpen.faithful_of_free (R := K) (S := L)).pure
    (Module.Finite.equiv e.coordinates.toLinearEquiv)

end SchemeCenter
end
end PhaseTwo.DerivedCover

