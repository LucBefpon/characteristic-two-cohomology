import PhaseTwo.EtaleModel

/-! # Étale arrows defined on the whole affine model -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- The map of spectra is defined on the whole product and is étale
in a neighborhood of the marked point. -/
structure Arrow (x : A →ₐ[K] K) (y : B →ₐ[K] K) where
  f : A →ₐ[K] B
  point : y.comp f = x
  jet : JetAt f y

namespace Arrow

variable {S : Type} [CommRing S] [Algebra K S] {x : A →ₐ[K] K} {y : B →ₐ[K] K}
    {z : S →ₐ[K] K}

def trans (a : Arrow x y) (b : Arrow y z) : Arrow x z :=
  ⟨b.f.comp a.f,by rw [← AlgHom.comp_assoc,b.point,a.point],
    b.jet.comp (by rw [b.point]; exact a.jet)⟩

def iso (e : A ≃ₐ[K] B) (h : y.comp e.toAlgHom = x) : Arrow x y :=
  ⟨e.toAlgHom,h,JetAt.of_equiv _ _⟩

def isoInv (e : B ≃ₐ[K] A) (h : x.comp e.toAlgHom = y) : Arrow x y :=
  iso e.symm (by
    rw [← h]
    apply AlgHom.ext
    intro a
    rw [AlgHom.comp_apply,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply])

open PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge

theorem etale [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (a : Arrow x y) : EtaleModelAt x y := by
  obtain ⟨d,hd,hf⟩ := Etale.jet_iff.mp a.jet
  have hu : IsUnit (y d) := hd ▸ isUnit_one
  refine ⟨d,awayLiftAlgHom y hu,(loc K d).comp a.f,loc_eval hu,?_,hf⟩
  rw [← AlgHom.comp_assoc,loc_eval,a.point]

end Arrow

end
end PhaseTwo.Manuscript.Local
