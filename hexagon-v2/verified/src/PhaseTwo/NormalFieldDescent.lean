import PhaseTwo.NormalFieldComparison
import PhaseTwo.RepDScalarDescent

/-! # Descending finiteness and all normalization properties -/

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

include hc in
theorem normal_down [IsDomain W] [IsIntegrallyClosed W] : IsIntegrallyClosed C := by
  let := Algebra.compHom W (algebraMap K L)
  let u : C →ₐ[K] W := { g with commutes' := hc.scalar }
  refine normal_of_cancel u hc.injective ?_
  rintro x b hn ⟨a,ha⟩
  exact clear_value hc x a b ha.symm fun _ h => mul_right_cancel₀
    ((map_ne_zero_iff _ hc.injective).mpr hn) h

variable (he : ∀ b, j (f b) = g (i b))
include hb hc he

theorem finite_down (h : j.toRingHom.Finite) : i.toRingHom.Finite := by
  apply Rep.finite_of_extensionMap L
  have heq : Rep.extensionMap L i =
      hc.equiv.symm.toAlgHom.comp (j.comp hb.equiv.toAlgHom) := by
    apply AlgHom.ext
    intro t
    apply hc.equiv.injective
    change hc.equiv _ = hc.equiv (hc.equiv.symm (j (hb.equiv t)))
    rw [AlgEquiv.apply_symm_apply]
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul c x =>
      rw [Rep.extensionMap,Algebra.TensorProduct.map_tmul,hc.equiv_tmul,hb.equiv_tmul,map_smul,he]
      rfl
  rw [heq]
  exact (RingHom.Finite.of_surjective hc.equiv.symm.toRingEquiv.toRingHom
    hc.equiv.symm.surjective).comp
    (h.comp (RingHom.Finite.of_surjective _ hb.equiv.surjective))

theorem squares_down (h : Local.Squares j.toRingHom) : Local.Squares i.toRingHom := by
  intro x
  obtain ⟨a,ha⟩ := h (g x)
  exact hb.range_descend hc i j he (show j a = g (x^2) by rw [map_pow]; exact ha)

omit he in
theorem descend_model [IsDomain B] [IsDomain U]
    (sep : (G.extendField L).separating)
    (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x))
    (hz : Normalizes X' Y' j) (hi : Function.Injective i)
    (he : ∀ b, j (f b) = g (i b)) (hr : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a) :
    ∃ Y : G.AlgebraAction C, Normalizes X Y i ∧ ∀ x, Y'.ρ (g x) = hc.coactionMap A (Y.ρ x) := by
  let := hz.target
  let := hz.normal
  obtain ⟨Y,hY,hY'⟩ := descend_action sep hb hc hx hz.equivariant hi (fun x => (he x).symm) hr
  exact ⟨Y,⟨inferInstance,hc.injective.isDomain g,normal_down hc,hi,hY,
    finite_down hb hc he hz.finite,squares_down hb hc he hz.squares,hr⟩,hY'⟩

end PhaseTwo.NormalField
