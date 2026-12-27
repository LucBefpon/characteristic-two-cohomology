import PhaseTwo.OrbitOrder

/-!
# Comparing quotients with the same kernel

Highest-vector lifting and the surviving weights depend only on the
kernel of an equivariant algebra quotient. Both applications here use
this observation for restrictions out of the same cup algebra.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Extension.OrbitGeometry
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {Z : G.AlgebraAction R}
    {f : B →ₐ[K] C} {g : B →ₐ[K] R}

theorem equiv_quotients (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : ∀ b, f b = 0 ↔ g b = 0) :
    ∃ e : C ≃ₐ[K] R, ∀ b, e (f b) = g b := by
  have hk : RingHom.ker f = RingHom.ker g := by ext b; exact he b
  let ef := Ideal.quotientKerAlgEquivOfSurjective hf
  let eg := Ideal.quotientKerAlgEquivOfSurjective hg
  refine ⟨(ef.symm.trans (Ideal.quotientEquivAlgOfEq K hk)).trans eg,?_⟩
  intro b
  simp only [ef,eg,AlgEquiv.trans_apply,Ideal.quotientKerAlgEquivOfSurjective_symm_apply,
    Ideal.quotientEquivAlgOfEq_mk,Ideal.quotientKerAlgEquivOfSurjective_mk]

theorem equivariant_quotients (hf : Function.Surjective f) (hg : Function.Surjective g)
    (fe : PointEquivariant X Y f) (ge : PointEquivariant X Z g)
    (he : ∀ b, f b = 0 ↔ g b = 0) :
    ∃ e : C ≃ₐ[K] R, PointEquivariant Y Z e.toAlgHom ∧ ∀ b, e (f b) = g b := by
  obtain ⟨e,he⟩ := equiv_quotients hf hg he
  refine ⟨e,?_,he⟩
  intro a v
  obtain ⟨b,rfl⟩ := hf v
  rw [← fe,AlgEquiv.coe_toAlgHom,he,he,ge]

theorem lift_quotients [Infinite K] (hf : Function.Surjective f) (hg : Function.Surjective g)
    (fe : PointEquivariant X Y f) (ge : PointEquivariant X Z g)
    (he : ∀ b, f b = 0 ↔ g b = 0)
    (h : HaboushPowerLift d X Z g) : HaboushPowerLift d X Y f := by
  obtain ⟨e,ho,he⟩ := equivariant_quotients hf hg fe ge he
  intro a v hv
  let w : Z.upperFixed F := ⟨e v.val,ho.map_upperFixed v.property⟩
  obtain ⟨k,u,hu,heq⟩ := h a w (ho.map_weight hv)
  refine ⟨k,u,hu,e.injective ?_⟩
  rw [he,map_pow]
  exact heq

theorem survive_quotients [Infinite K] (u : d.UpperIso X) (he : ∀ b, f b = 0 ↔ g b = 0) :
    survivingWeights u f = survivingWeights u g := by
  ext i
  exact not_congr (he _)

end
end PhaseTwo.Orbit
