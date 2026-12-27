import TargetBridgeField

/-! Replace only the affine algebra by its actual image in the generic
stalk, and transfer the prime-localization test along the resulting isomorphism. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false

variable {K Y R S : Type} [Field K] [TopologicalSpace Y] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] {P : LRS K Y} {U : Opens Y}

namespace Chart
variable (c : Chart P R U)

/-- A change of coordinates, keeping the original open and all its sections. -/
def change (e : S ≃ₐ[K] R) : Chart P S U where
  spec := c.spec.trans (homeomorphOfRingEquiv e.symm.toRingEquiv)
  coord := c.coord.comp e.toAlgHom
  loc x := by
    let := (c.eval x).toRingHom.toAlgebra
    let : IsLocalization.AtPrime (P.stalk x.val) (c.spec x).asIdeal := c.loc x
    let := ((P.germ x.property).comp (c.coord.comp e.toAlgHom)).toRingHom.toAlgebra
    exact IsLocalization.of_ringEquiv_left e.toRingEquiv
      (e.toRingEquiv.map_primeCompl_comap_eq (c.spec x).asIdeal) (fun _ => rfl)

variable (g : Generic P) (hu : (U : Set Y).Nonempty)

def imageMap : R →ₐ[K] g.E := (g.sheaf.gen hu).comp c.coord

def image : Subalgebra K g.E := (c.imageMap g hu).range

variable [IsDomain R]

def imageIso : R ≃ₐ[K] c.image g hu :=
  AlgEquiv.ofInjective (c.imageMap g hu) (c.eval_injective ⟨g.η,generic_mem g.point hu⟩)

theorem image_value (r : c.image g hu) :
    c.imageMap g hu ((c.imageIso g hu).symm r) = r :=
  congrArg Subtype.val ((c.imageIso g hu).apply_symm_apply r)

theorem image_fraction : IsFractionRing (c.image g hu) g.E := by
  let := (c.imageMap g hu).toRingHom.toAlgebra
  let : IsFractionRing R g.E := c.fraction g.point (generic_mem g.point hu)
  exact IsFractionRing.of_ringEquiv_left (c.imageIso g hu).symm.toRingEquiv
    fun a => (c.image_value g hu a).symm

theorem image_ft [Algebra.FiniteType K R] : Algebra.FiniteType K (c.image g hu) :=
  Algebra.FiniteType.equiv inferInstance (c.imageIso g hu)

theorem image_normal [IsIntegrallyClosed R] : IsIntegrallyClosed (c.image g hu) :=
  IsIntegrallyClosed.of_equiv (c.imageIso g hu).toRingEquiv

#print axioms change
#print axioms image_fraction
#print axioms image_ft
#print axioms image_normal

end Chart
end
end TargetBridge
