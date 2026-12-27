import PhaseTwo.GaloisVectorRational

/-! # The actual coaction commutes with the splitting-field equivalence -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)
open GaloisAction
open Label CharTwo.AffineGroup HeightField TensorProduct.AlgebraTensorModule
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {i : I}
    (h : (HeightField.action E X).rep.Intertwines (HeightField.action E X).rep (s.pr i))
include h
variable [FiniteDimensional K E] [IsGalois K E]

omit h [FiniteDimensional K E] [IsGalois K E] in
theorem tensor_subtype_injective {M : Type} [AddCommGroup M] [Module E M]
    (U : Submodule E M) :
    Function.Injective (TensorProduct.map U.subtype
      (LinearMap.id : E ⊗[K] A →ₗ[E] E ⊗[K] A)) := by
  intro x y he
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  apply U.subtype_injective
  have h₀ := congrArg (Bar.FiniteGroup.slice u) he
  rwa [Bar.FiniteGroup.slice_map,Bar.FiniteGroup.slice_map] at h₀

theorem extendEquiv_one (x : s.fixedSpace i) :
    (s.geometricRep h).coact (s.extendEquiv i ((1:E) ⊗ₜ[s.field i] x)) =
      tensorEquiv (s.field i) (s.extendEquiv i) A
        ((1:E) ⊗ₜ[s.field i] (s.fixedRep h).coact x) := by
  apply tensor_subtype_injective (A := A) (LinearMap.range (s.pr i))
  have hf (y : s.fixedSpace i) :
      (LinearMap.range (s.pr i)).subtype (s.extendEquiv i ((1:E) ⊗ₜ[s.field i] y)) =
        rise (s.field i) (s.fixedEmbed i y) := by
    rw [Submodule.subtype_apply,s.extendEquiv_tmul,one_smul,s.rise_fixedEmbed]
  rw [← s.geometricRep_intertwines h _,
    tensorEquiv_map (s.field i) (s.extendEquiv i) (s.fixedEmbed i) _ hf,
    ← s.fixedEmbed_intertwines h _,hf]
  exact rise_coaction (s.field i) X _

/-- The comparison on arbitrary tensors, with both horizontal arrows isomorphisms. -/
theorem extendEquiv_coaction (x : E ⊗[s.field i] s.fixedSpace i) :
    (s.geometricRep h).coact (s.extendEquiv i x) =
      tensorEquiv (s.field i) (s.extendEquiv i) A (((s.fixedRep h).coact.baseChange E) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c y =>
    rw [show c ⊗ₜ[s.field i] y = c • ((1:E) ⊗ₜ[s.field i] y) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,map_smul,s.extendEquiv_one h,
      map_smul,map_smul,LinearMap.baseChange_tmul]

theorem fixedRep_split :
    (s.fixedRep h).TestMap (HeightField.action (s.field i) X).rep (s.fixedEmbed i) ∧
    (HeightField.action (s.field i) X).rep.TestMap (s.fixedRep h) (s.fixedProject i) ∧
    (s.fixedProject i).comp (s.fixedEmbed i) = LinearMap.id :=
  ⟨(Representation.intertwines_test _ _ _).mp (s.fixedEmbed_intertwines h),
   (Representation.intertwines_test _ _ _).mp (s.fixedProject_intertwines h),
   LinearMap.ext (s.fixedProject_fixedEmbed i)⟩

end System
end
end PhaseTwo.GaloisBlock
