import CharTwo.ScalarDescent

/-!
# Compatibility of scalar extension with algebra equivalences

To descend an equivalence it suffices to know that it carries the
original algebra into the original target algebra. The inverse inclusion
then follows by taking coefficients.
-/
namespace CharTwo.Scalar.Extends
noncomputable section
set_option autoImplicit false
variable {K L A B C D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [CommRing C] [Algebra K C] [CommRing D] [Algebra L D]
    {i : A →+* B} {j : C →+* D} (h : Extends K L i) (k : Extends K L j)

include h in
theorem transport (f : A ≃ₐ[K] C) (g : B ≃ₐ[L] D) (he : ∀ a, g (i a) = j (f a)) :
    Extends K L j := by
  refine h.quotient f.toAlgHom g.toAlgHom f.surjective g.surjective he ?_
  intro u x hx
  have hx' : x = 0 := g.injective (hx.trans (map_zero g).symm)
  rw [hx',map_zero,map_zero]

include h k in
theorem descend (e : B ≃ₐ[L] D) (he : ∀ a, ∃ c, j c = e (i a)) :
    ∃ f : A ≃ₐ[K] C, ∀ a, j (f a) = e (i a) := by
  choose v hv using he
  let g : A →ₐ[K] C := {
    toFun := v
    map_zero' := k.injective (by rw [hv,map_zero,map_zero,map_zero])
    map_one' := k.injective (by rw [hv,map_one,map_one,map_one])
    map_add' := fun a b => k.injective (by rw [hv,map_add,map_add,map_add,hv,hv])
    map_mul' := fun a b => k.injective (by rw [hv,map_mul,map_mul,map_mul,hv,hv])
    commutes' := fun c => k.injective (by rw [hv,h.scalar,e.commutes,k.scalar]) }
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      exact h.injective (e.injective ((hv a).symm.trans ((congrArg j hab).trans (hv b))))
    intro c
    exact h.range_descend k g e.toAlgHom (fun a => (hv a).symm) (e.apply_symm_apply (j c))
  exact ⟨AlgEquiv.ofBijective g hg,hv⟩

end
end CharTwo.Scalar.Extends
