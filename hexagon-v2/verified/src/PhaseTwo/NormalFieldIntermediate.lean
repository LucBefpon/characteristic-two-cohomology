import PhaseTwo.NormalFieldFractions

/-! # Arbitrary scalar extension of equivariant intermediate algebras -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {X' : (G.extendField L).AlgebraAction U} {Y' : (G.extendField L).AlgebraAction W}

theorem scalar_equivariant (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x))
    (hy : ∀ y, Y'.ρ (g y) = hc.coactionMap A (Y.ρ y))
    (he : ∀ b, j (f b) = g (i b)) (h : X.Equivariant Y i) : X'.Equivariant Y' j := by
  apply equivariant_iff.mpr
  intro z
  obtain ⟨t,rfl⟩ := hb.equiv.surjective z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul d x =>
    rw [hb.equiv_tmul,map_smul,map_smul,map_smul,map_smul,he,hx,hy,equivariant_iff.mp h]
    apply congrArg (fun v => d • v)
    generalize X.ρ x = z
    induction z using TensorProduct.inductionOn with
    | add x y h₁ h₂ => simp only [map_add,h₁,h₂]
    | tmul x y => rw [Algebra.TensorProduct.map_tmul,hc.coactionMap_tmul,
        hb.coactionMap_tmul,Algebra.TensorProduct.map_tmul,he]; rfl

theorem scalar_intermediate [IsDomain U] (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x))
    (hy : ∀ y, Y'.ρ (g y) = hc.coactionMap A (Y.ρ y))
    (he : ∀ b, j (f b) = g (i b)) (h : Rep.Intermediate X Y i) :
    Rep.Intermediate X' Y' j := by
  let := h.target
  let := hb.injective.isDomain f
  refine ⟨target_domain hb hc h.injective he h.birational,induced_injective hb hc h.injective he,
    scalar_equivariant hb hc hx hy he h.equivariant,?_,target_integral hc he h.integral⟩
  intro z
  obtain ⟨a,b,hb',hz⟩ := fractions hc he h.birational z
  exact ⟨a,f b,(map_ne_zero_iff _ hb.injective).mpr hb',hz⟩

end PhaseTwo.NormalField
