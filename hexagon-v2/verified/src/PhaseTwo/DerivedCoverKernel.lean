import PhaseTwo.DerivedCoverOrbit
import PhaseTwo.RepDCover

/-!
# The finite character set of a scheme kernel
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open _root_.PhaseTwo.Rep

variable {B R : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {L : AffineGroup K B} {π : L.Hom G}

abbrev kernelRestrict (π : L.Hom G) : B →ₐ[K] isoKernel π :=
  Ideal.Quotient.mkₐ K (Ideal.map π.pull G.m)

def KernelCharacter (π : L.Hom G) (a : B) : Prop :=
  L.ε a = 1 ∧
  ∀ ⦃R : Type⦄ [CommRing R] [Algebra K R] (x y : L.Point R),
    π.point x = 1 → π.point y = 1 → (x*y).eval a = x.eval a * y.eval a

theorem kernel_lift {x : L.Point R} (hx : π.point x = 1) :
    ∃ p : isoKernel π →ₐ[K] R, p.comp (kernelRestrict π) = x.eval := by
  obtain ⟨p,hp⟩ := (kernelPoint π R).surjective ⟨x,hx⟩
  exact ⟨p,congrArg (fun u => u.val.eval) hp⟩

theorem kernel_congr {x : L.Point R} (hx : π.point x = 1) {a b : B}
    (h : kernelRestrict π a = kernelRestrict π b) : x.eval a = x.eval b := by
  obtain ⟨p,hp⟩ := kernel_lift hx
  rw [← hp,AlgHom.comp_apply,AlgHom.comp_apply,h]

theorem generic_kernel (π : L.Hom G) : π.point (⟨kernelRestrict π⟩ : L.Point (isoKernel π)) = 1 :=
  (kernelPoint π _ (AlgHom.id K _)).property

theorem kernel_coproduct (π : L.Hom G) :
    ∃ δ : isoKernel π →ₐ[K] isoKernel π ⊗[K] isoKernel π, ∀ a, KernelCharacter π a →
      δ (kernelRestrict π a) = kernelRestrict π a ⊗ₜ[K] kernelRestrict π a := by
  let l : isoKernel π →ₐ[K] isoKernel π ⊗[K] isoKernel π := includeLeft
  let r : isoKernel π →ₐ[K] isoKernel π ⊗[K] isoKernel π := includeRight
  let x := kernelPoint π _ l
  let y := kernelPoint π _ r
  obtain ⟨δ,hδ⟩ := kernel_lift (π := π) (x := x.val*y.val)
    (by rw [map_mul,show π.point x.val = 1 from x.property,
      show π.point y.val = 1 from y.property,one_mul])
  refine ⟨δ,fun a ha => ?_⟩
  rw [← AlgHom.comp_apply,hδ,ha.2 x.val y.val x.property y.property]
  change (kernelRestrict π a ⊗ₜ[K] (1 : isoKernel π)) *
    ((1 : isoKernel π) ⊗ₜ[K] kernelRestrict π a) = _
  rw [tmul_mul_tmul,mul_one,one_mul]

theorem kernel_characters_finite (hπ : π.pull.toRingHom.Finite) :
    (kernelRestrict π '' {a | KernelCharacter π a}).Finite := by
  let := isoKernel_finite (π := π) hπ
  obtain ⟨δ,hδ⟩ := kernel_coproduct π
  apply (finite_diagonal δ.toLinearMap).subset
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨?_,hδ a ha⟩
  intro he
  have hz := kernel_congr (π := π) (x := (1 : L.Point K)) (map_one _)
    (he.trans (map_zero _).symm)
  rw [Point.one_eval,ha.1,map_one,map_zero] at hz
  exact one_ne_zero hz

end
end PhaseTwo.DerivedCover

