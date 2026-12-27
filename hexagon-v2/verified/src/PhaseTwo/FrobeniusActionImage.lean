import PhaseTwo.FrobeniusAction

/-! # Comparing two dominant group maps with the same image on functions -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
open Algebra.TensorProduct
variable {J : AffineGroup K R}

omit [CharP K 2] in
theorem double_injective (f : B →ₐ[K] A) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f f) := by
  obtain ⟨r,hr⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hr' (b : B) : r (f b) = b := LinearMap.congr_fun hr b
  suffices Function.LeftInverse (TensorProduct.map r r) (Algebra.TensorProduct.map f f) from
    this.injective
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul b c => rw [Algebra.TensorProduct.map_tmul,TensorProduct.map_tmul,hr',hr']

omit [CharP K 2] in
theorem compatible_comul (f : G.Hom H) (g : G.Hom J) (hf : Function.Injective f.pull)
    (p : R →ₐ[K] B) (h : ∀ r, f.pull (p r) = g.pull r) (r : R) :
    H.Δ (p r) = Algebra.TensorProduct.map p p (J.Δ r) := by
  apply double_injective f.pull hf
  rw [← f.comul,h,g.comul]
  generalize J.Δ r = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b c =>
    rw [Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul,h,h]

omit [CharP K 2] in
theorem image_equiv (f : G.Hom H) (g : G.Hom J)
    (hf : Function.Injective f.pull) (hg : Function.Injective g.pull)
    (he : f.pull.range = g.pull.range) :
    ∃ e : R ≃ₐ[K] B, ∀ x, f.pull (e x) = g.pull x := by
  let d := (AlgEquiv.ofInjective g.pull hg).trans (Subalgebra.equivOfEq _ _ he.symm)
  let a := AlgEquiv.ofInjective f.pull hf
  refine ⟨d.trans a.symm,fun x => ?_⟩
  change (a (a.symm (d x))).val = g.pull x
  rw [AlgEquiv.apply_symm_apply]
  rfl

omit [CharP K 2] in
theorem image_iso (f : G.Hom H) (g : G.Hom J)
    (hf : Function.Injective f.pull) (hg : Function.Injective g.pull)
    (he : f.pull.range = g.pull.range) :
    ∃ i : H.Isomorphism J, i.hom.comp f = g := by
  obtain ⟨d,hd⟩ := image_equiv f g hf hg he
  have hi (b : B) : g.pull (d.symm b) = f.pull b := by
    rw [← hd,AlgEquiv.apply_symm_apply]
  let i : H.Isomorphism J := {
    hom := Hom.ofComul d.toAlgHom (compatible_comul f g hf d.toAlgHom hd)
    inv := Hom.ofComul d.symm.toAlgHom (compatible_comul g f hg d.symm.toAlgHom hi)
    left := Hom.ext (AlgHom.ext fun b => d.apply_symm_apply b)
    right := Hom.ext (AlgHom.ext fun r => d.symm_apply_apply r) }
  exact ⟨i,Hom.ext (AlgHom.ext hd)⟩

omit [CharP K 2] in
theorem cancel (f : G.Hom H) (hf : Function.Injective f.pull)
    {u v : H.Hom J} (he : u.comp f = v.comp f) : u = v := by
  apply Hom.ext
  apply AlgHom.ext
  intro r
  exact hf (congrArg (fun m : G.Hom J => m.pull r) he)

end PhaseTwo.FrobeniusAction
