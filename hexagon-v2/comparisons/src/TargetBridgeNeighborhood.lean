import TargetBridgeImmersion
import TargetBridgeSpec
import TargetBridgeField

/-! Affine opens supplied as genuine open immersions from spectra. There
is no chosen chart algebra inside a field, nor a localization argument
required of the user at the level of sections or germs. -/
namespace TargetBridge
open TopologicalSpace Char2Atlas LRS LRS.Hom
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R Y : Type} [Field K] [CommRing R] [Algebra K R]
    [TopologicalSpace Y] {P : LRS K Y}

namespace LRS.Hom.IsOpenImmersion
variable {f : Hom (Spec K R) P} (hf : IsOpenImmersion f)

def coords : R →ₐ[K] P.obj hf.image :=
  (hf.interiorEquiv le_rfl).symm.toAlgHom.comp
    (Fractions.coord (fun x => x) K (preimage f.cont hf.image))

theorem coords_germ (p : PrimeSpectrum R) (r : R) :
    f.map p (P.germ (U := hf.image) (y := f.pt p) ⟨p, rfl⟩ (hf.coords r)) =
      algebraMap R (Localization.AtPrime p.asIdeal) r := by
  have m : f.pt p ∈ hf.image := ⟨p,rfl⟩
  have he : f.pull hf.image (hf.coords r) =
      Fractions.coord (fun x => x) K (preimage f.cont hf.image) r :=
    (hf.interiorEquiv le_rfl).apply_symm_apply _
  exact (f.pull_germ p m (hf.coords r)).symm.trans
    (congrArg ((Spec K R).germ (U := preimage f.cont hf.image) (y := p) m) he)

theorem coords_localization (p : PrimeSpectrum R) :
    letI := ((P.germ (U := hf.image) (y := f.pt p) ⟨p,rfl⟩).comp hf.coords).toRingHom.toAlgebra
    IsLocalization.AtPrime (P.stalk (f.pt p)) p.asIdeal := by
  let := ((P.germ (U := hf.image) (y := f.pt p) ⟨p,rfl⟩).comp hf.coords).toRingHom.toAlgebra
  let e : P.stalk (f.pt p) ≃ₐ[K] Localization.AtPrime p.asIdeal :=
    AlgEquiv.ofBijective _ (hf.iso p)
  let a : P.stalk (f.pt p) ≃ₐ[R] Localization.AtPrime p.asIdeal :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (hf.coords_germ p)
  exact IsLocalization.isLocalization_of_algEquiv p.asIdeal.primeCompl a.symm

def asChart : Chart P R hf.image where
  spec := hf.param.symm
  coord := hf.coords
  loc := by
    intro x
    obtain ⟨p, rfl⟩ := hf.param.surjective x
    rw [Homeomorph.symm_apply_apply]
    exact hf.coords_localization p

#print axioms coords_germ
#print axioms asChart

end LRS.Hom.IsOpenImmersion

/-- The local condition on a finite type K-scheme, without quasi-compactness. -/
def AffineOpens (P : LRS K Y) : Prop :=
  ∀ y : Y, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
    (f : Hom (Spec K B) P), IsOpenImmersion f ∧ y ∈ Set.range f.pt

theorem AffineOpens.locally (h : AffineOpens P) : LocallyFT P := by
  intro y
  obtain ⟨B, _, _, _, f, hf, hy⟩ := h y
  exact ⟨{ dom := hf.image, mem := hy, B := B, chart := hf.asChart }⟩

#print axioms AffineOpens.locally

end
end TargetBridge
