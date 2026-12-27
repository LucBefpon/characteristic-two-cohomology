import PhaseTwo.OrbitFieldIdeal
import PhaseTwo.OrbitFieldModel
import PhaseTwo.HeightScalarTower

/-! # Comparing the orbit ideal across two models of the extended action -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open Orbit
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]

theorem along_orbit {R : Type} [CommRing R] [Algebra K R] {H : AffineGroup K R}
    (u : H.Hom G) (X : G.AlgebraAction B) (p : B →ₐ[K] K) :
    (X.alongHom u).orbitAt p = u.pull.comp (X.orbitAt p) := by
  have h := X.orbitAt_comp p (u.point H.generic)
  rw [orbitAt,alongHom_point,map_inv]
  exact h.symm

theorem along_ideal {R : Type} [CommRing R] [Algebra K R] {H : AffineGroup K R}
    (u : H.Isomorphism G) (X : G.AlgebraAction B) (p : B →ₐ[K] K) :
    ideal (X.alongHom u.hom) p = ideal X p := by
  have e (a : A) : u.inv.pull (u.hom.pull a) = a :=
    DFunLike.congr_fun (congrArg Hom.pull u.right) a
  ext b
  change (X.alongHom u.hom).orbitAt p b = 0 ↔ X.orbitAt p b = 0
  rw [along_orbit,AlgHom.comp_apply,map_eq_zero_iff _ (Function.LeftInverse.injective e)]

variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
variable {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hx : FieldTest.Compatible h X Y)
variable {D : Type} [CommRing D] [Algebra L D]
    {i : B →+* D} (w : Scalar.Extends K L i)
    {Z : (G.extendField L).AlgebraAction D} (hz : FieldTest.Compatible w X Z)
    {p : C →ₐ[L] L} {q : D →ₐ[L] L} (hp : ∀ b, p (j b) = q (i b))

def models : C ≃ₐ[L] D := h.equiv.symm.trans w.equiv

theorem models_apply (b : B) : models h w (j b) = i b := by
  rw [← h.equiv_one,models,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,w.equiv_one]

include hx hz hp in
theorem orbit_models : (Z.orbitAt q).comp (models h w).toAlgHom = Y.orbitAt p := by
  apply FieldTest.ext h
  intro b
  rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,models_apply]
  change w.point (Z.orbitAt q) b = h.point (Y.orbitAt p) b
  have e : w.point ((Algebra.ofId L (L ⊗[K] A)).comp q) =
      h.point ((Algebra.ofId L (L ⊗[K] A)).comp p) :=
    AlgHom.ext fun a => congrArg (algebraMap L (L ⊗[K] A)) (hp a).symm
  rw [orbitAt,orbitAt,hx,hz,e]

include hx hz hp in
theorem orbit_ideal_models (I : Ideal B) :
    I.map j = ideal Y p ↔ I.map i = ideal Z q := by
  let f := models h w
  have e : f.toRingHom.comp j = i := RingHom.ext (models_apply h w)
  have em (c : C) : f c ∈ I.map i ↔ c ∈ I.map j := by
    rw [← e,← Ideal.map_map]
    exact Ideal.apply_mem_of_equiv_iff (f := f.toRingEquiv)
  have ey (c : C) : f c ∈ ideal Z q ↔ c ∈ ideal Y p := by
    change Z.orbitAt q (f c) = 0 ↔ Y.orbitAt p c = 0
    rw [← orbit_models h hx w hz hp]
    rfl
  constructor
  · intro he
    ext d
    obtain ⟨c,rfl⟩ := f.surjective d
    rw [em,ey,he]
  intro he
  ext c
  rw [← em,← ey,he]

end
end PhaseTwo.OrbitField
