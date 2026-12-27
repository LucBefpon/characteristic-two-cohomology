import PhaseTwo.OrbitFieldChainSharp
import PhaseTwo.OrbitFieldIdeal
import PhaseTwo.FrobeniusActionScalar

/-! # Coordinate ideals of image subgroups and their transport -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {H : AffineGroup K B} {C : Type} [CommRing C] [Algebra K C] {J : AffineGroup K C}


theorem closed_iso {f : H.Hom G} {g : J.Hom G}
    (hf : f.ClosedImmersion) (hg : g.ClosedImmersion) (he : imageIdeal f = imageIdeal g) :
    ∃ i : H.Isomorphism J, g.comp i.hom = f := by
  obtain ⟨u,v,e,_,l,r⟩ := hf.unique_of_range hg (by
    intro S _ _
    apply Subgroup.ext
    intro z
    rw [hf.points,hg.points]
    exact iff_of_eq (congrArg (· ≤ RingHom.ker z.eval.toRingHom) he))
  exact ⟨⟨u,v,l,r⟩,e⟩

theorem iso_pull (e : H.Isomorphism G) : Function.Bijective e.hom.pull := by
  have h (a : A) : e.inv.pull (e.hom.pull a) = a := by
    rw [← Hom.comp_pull,e.right];rfl
  have k (b : B) : e.hom.pull (e.inv.pull b) = b := by
    rw [← Hom.comp_pull,e.left];rfl
  exact ⟨Function.LeftInverse.injective h,Function.RightInverse.surjective k⟩

theorem imageIdeal_iso (f : H.Hom G) (e : J.Isomorphism H) :
    imageIdeal (f.comp e.hom) = imageIdeal f := by
  apply Ideal.ext
  intro a
  change e.hom.pull (f.pull a) = 0 ↔ f.pull a = 0
  rw [← map_zero e.hom.pull,(iso_pull e).1.eq_iff]

theorem imageIdeal_scalar (L : Type) [Field L] [Algebra K L] (f : H.Hom G) :
    (imageIdeal f).map (Scalar.incl K L A) = imageIdeal (f.scalarExtension L) :=
  OrbitField.kernel_map (Scalar.Extends.original K L A) (Scalar.Extends.original K L B)
    f.pull (f.scalarExtension L).pull (fun _ => Hom.scalarExtension_pull f L _ _)

theorem imageIdeal_scalar_comp (L : Type) [Field L] [Algebra K L] (f : H.Hom G) (g : J.Hom H) :
    (imageIdeal (f.comp g)).map (Scalar.incl K L A) =
      imageIdeal ((f.scalarExtension L).comp (g.scalarExtension L)) := by
  apply OrbitField.kernel_map (Scalar.Extends.original K L A) (Scalar.Extends.original K L C)
  intro a
  rw [Hom.comp_pull,Scalar.incl_apply,Hom.comp_pull,Hom.scalarExtension_pull,Hom.scalarExtension_pull]
  rfl

end
end PhaseTwo.OrbitFieldChain
