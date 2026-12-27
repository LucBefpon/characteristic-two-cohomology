import PhaseTwo.OrbitFieldSplitRational
import PhaseTwo.HeightRational
import CharTwo.BaseAction

/-! # Compatible splitting for every rationally stable, geometrically reduced kernel -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A B L C : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    {S : ↥X.lieInvariants →+ ↥X.lieInvariants}
open HeightField

/-- Submodule stability is checked by all coefficient operators.
This works over a finite ground field as well. -/
theorem Simultaneous.stable (h : Simultaneous X j Y S)
    {I : Ideal B} (hi : (I.map j).IsRadical)
    (hs : ∀ v, ∀ b ∈ I, X.rep.action v b ∈ I)
    (x : X.lieInvariants) (hx : x.val ∈ I) : (S x).val ∈ I := by
  refine h.preserves _ hi ?_ x hx
  intro g b hb
  have he := h.scalar.coaction_of_point X Y h.compatible
  let P := I.restrictScalars K
  have hm (b : C) : b ∈ extendSpace h.scalar P ↔ b ∈ I.map j := by
    rw [mem_extendSpace,h.scalar.mem_map]
    rfl
  rw [act_apply,← hm]
  exact extended_stable h.scalar he (P := P) hs _ _ ((hm b).mpr hb)

variable {D : Type} [CommRing D] [Algebra K D] [IsReduced (L ⊗[K] D)]

theorem Simultaneous.kernel (h : Simultaneous X j Y S) (f : B →ₐ[K] D)
    (hf : ∀ v b, f b = 0 → f (X.rep.action v b) = 0)
    (x : X.lieInvariants) (hx : f x.val = 0) : f (S x).val = 0 := by
  refine h.stable (I := RingHom.ker f.toRingHom) ?_ hf x hx
  let w := Scalar.Extends.original K L D
  let e := FieldTest.map h.scalar w f
  rw [OrbitField.kernel_map h.scalar w f e (FieldTest.map_apply h.scalar w f)]
  rintro y ⟨n,hn⟩
  change e (y^n) = 0 at hn
  rw [map_pow] at hn
  exact IsNilpotent.eq_zero ⟨n,hn⟩

theorem Simultaneous.equivariant (h : Simultaneous X j Y S)
    {Z : G.AlgebraAction D} {f : B →ₐ[K] D} (hf : X.Equivariant Z f)
    (x : X.lieInvariants) (hx : f x.val = 0) : f (S x).val = 0 := by
  refine h.kernel f ?_ x hx
  intro v b hb
  rw [← Equivariant.on_rep hf,hb,map_zero]
end
end PhaseTwo.OrbitFieldSplit
