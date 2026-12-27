import CharTwo.VertexRationalMaps

/-!
# Exact sequences and naturality of the action on test rings
-/

namespace CharTwo.AffineGroup.Representation
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A M N P S R : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}

theorem onTest_natural (V : G.Representation M) (e : S →ₐ[K] R)
    (g : G.Point S) (x : S ⊗[K] M) :
    TensorProduct.map e.toLinearMap LinearMap.id (onTest V S g x) =
      onTest V R (Point.extend e g) (TensorProduct.map e.toLinearMap LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s m =>
    rw [onTest_tmul,TensorProduct.map_tmul,LinearMap.id_apply,onTest_tmul]
    generalize V.coact m = t
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => simp only [map_add,smul_add,ht,hr]
    | tmul n a =>
      rw [specialize_tmul,specialize_tmul,TensorProduct.smul_tmul',TensorProduct.smul_tmul',
        smul_eq_mul,smul_eq_mul,TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[K] n) (map_mul e s (g.eval a))

variable (S : Type) [CommRing S] [Algebra K S]

theorem injective_test {f : M →ₗ[K] N} (hf : Function.Injective f) :
    Function.Injective (f.baseChange S) := by
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hi : Function.LeftInverse (r.baseChange S) (f.baseChange S) := by
    intro x
    rw [←LinearMap.comp_apply,←LinearMap.baseChange_comp,hr,LinearMap.baseChange_id]
    rfl
  exact hi.injective

theorem exact_test {f : M →ₗ[K] N} {p : N →ₗ[K] P}
    (h : Function.Exact f p) (hp : Function.Surjective p) :
    Function.Exact (f.baseChange S) (p.baseChange S) := by
  obtain ⟨r,hr⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have mem (x : S ⊗[K] N) : x - r.baseChange S (p.baseChange S x) ∈ (f.baseChange S).range := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add,map_add,←sub_add_sub_comm]
      exact Submodule.add_mem _ hx hy
    | tmul s n =>
      have hn : p (n - r (p n)) = 0 := by
        rw [map_sub,←LinearMap.comp_apply,hr,LinearMap.id_apply,sub_self]
      obtain ⟨m,hm⟩ := (h _).mp hn
      exact ⟨s ⊗ₜ[K] m,by rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul,hm,TensorProduct.tmul_sub]⟩
  intro x
  constructor
  · intro hx
    have ht := mem x
    rw [hx,map_zero,sub_zero] at ht
    exact ht
  rintro ⟨y,rfl⟩
  have he : p.comp f = 0 := LinearMap.ext fun m => (h _).mpr ⟨m,rfl⟩
  rw [←LinearMap.comp_apply,←LinearMap.baseChange_comp,he,LinearMap.baseChange_zero]
  rfl

end
end CharTwo.AffineGroup.Representation
