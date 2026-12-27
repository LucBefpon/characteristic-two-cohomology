import PhaseTwo.KernelFieldPull
import PhaseTwo.RepMotion

/-! # Density is intrinsic to a field-valued point and its geometric orbit -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000

open Algebra.TensorProduct
variable {K A B L E : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Field L] [Algebra K L] [Field E] [Algebra K E]

theorem coeff_fieldOrbit (X : G.AlgebraAction B) (p : B →ₐ[K] L) (i : L →ₐ[K] E)
    (z : L ⊗[K] B) :
    fieldOrbit X (i.comp p) (coeff i B z) = coeff i A (fieldOrbit X p z) := by
  have hc (c : L) : coeff i A (algebraMap L (L ⊗[K] A) c) =
      algebraMap E (E ⊗[K] A) (i c) := coeff_apply i c (1 : A)
  have he : (coeff i A).comp (includeLeft.comp p) = includeLeft.comp (i.comp p) :=
    AlgHom.ext fun b => hc (p b)
  have hu : Point.extend (coeff i A) (⟨includeRight⟩ : G.Point (L ⊗[K] A)) =
      (⟨includeRight⟩ : G.Point (E ⊗[K] A)) := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change coeff i A (1 ⊗ₜ[K] a) = 1 ⊗ₜ[K] a
    rw [coeff_apply,map_one]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul c b =>
    rw [coeff_apply,fieldOrbit,fieldOrbit,Scalar.extend_tmul,Scalar.extend_tmul,map_mul,
      hc,← AlgHom.comp_apply,X.point_extend,he,map_inv,hu]

theorem dense_transport (X : G.AlgebraAction B) (p : B →ₐ[K] L) (i : L →ₐ[K] E) :
    DenseAt X (i.comp p) ↔ DenseAt X p := by
  let := i.toAlgebra
  have hb := coeff_extends i B
  have ha := coeff_extends i A
  constructor
  · intro hd x y h
    apply hb.injective
    apply hd
    change fieldOrbit X (i.comp p) (coeff i B x) = fieldOrbit X (i.comp p) (coeff i B y)
    rw [coeff_fieldOrbit,coeff_fieldOrbit,h]
  intro h
  have he : fieldOrbit X (i.comp p) = FieldTest.map hb ha (fieldOrbit X p) := by
    apply FieldTest.ext hb
    intro b
    rw [FieldTest.map_apply]
    exact coeff_fieldOrbit X p i b
  rw [DenseAt,he]
  exact FieldTest.map_injective hb ha h

variable {C : Type} [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hc : FieldTest.Compatible h X Y)

include hc in
theorem dense_translate {p : B →ₐ[K] L} (hd : DenseAt X p) (g : G.Point L) :
    DenseAt X (X.point p g) := by
  obtain ⟨q,rfl⟩ := (FieldTest.points h (R := L)).symm.surjective p
  change DenseAt X (h.point q) at hd
  change DenseAt X (X.point (h.point q) g)
  obtain ⟨u,rfl⟩ := (G.restrictPoint L L).surjective g
  rw [← hc L q u,← fieldOrbit_injective h hc]
  have he : Y.point q u = Rep.move Y q u⁻¹ := by
    rw [Rep.move,Y.orbitAt_comp,inv_inv]
    rfl
  rw [he]
  exact Rep.move_injective ((fieldOrbit_injective h hc _).mpr hd) _

end
end PhaseTwo.KernelField
