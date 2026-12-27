import PhaseTwo.NormalOrbitLiteral

/-! # Commutants transported across test-equivariant linear equivalences -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {V : G.Representation M} {W : G.Representation N}
    (e : M ≃ₗ[K] N) (he : V.TestMap W e.toLinearMap)

theorem conjugate_apply (f : Module.End K M) (x : M) :
    e.conjAlgEquiv K f (e x) = e (f x) := by
  change e (f (e.symm (e x))) = _
  rw [e.symm_apply_apply]

include he in
theorem commutant_map :
    (commutant V).map (e.conjAlgEquiv K).toAlgHom = commutant W := by
  have hc (θ : G.Dual) (x : M) : W.action θ (e x) = e (V.action θ x) :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr he) θ x
  apply Subalgebra.ext
  intro f
  obtain ⟨f,rfl⟩ := (e.conjAlgEquiv K).surjective f
  rw [Subalgebra.mem_map,mem_commutant,Bar.FiniteGroup.intertwines_all]
  constructor
  · rintro ⟨p,hp,hf⟩ θ y
    have hpf : p = f := (e.conjAlgEquiv K).injective hf
    subst p
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [conjugate_apply,hc,hc,conjugate_apply,
      (Bar.FiniteGroup.intertwines_all _ _ _).mp (mem_commutant.mp hp)]
  intro hf
  refine ⟨f,mem_commutant.mpr ((Bar.FiniteGroup.intertwines_all _ _ _).mpr ?_),rfl⟩
  intro θ x
  have h := hf θ (e x)
  rw [conjugate_apply,hc,hc,conjugate_apply] at h
  exact e.injective h

def commutant_congr : commutant V ≃ₐ[K] commutant W :=
  ((e.conjAlgEquiv K).subalgebraMap (commutant V)).trans
    (Subalgebra.equivOfEq _ _ (commutant_map e he))

theorem commutant_congr_apply (f : commutant V) (x : M) :
    (commutant_congr e he f).val (e x) = e (f.val x) :=
  conjugate_apply e f.val x

end PhaseTwo.NormalOrbit
