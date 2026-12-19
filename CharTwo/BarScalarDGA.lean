import CharTwo.BarScalar

/-!
# Scalar extension is an isomorphism already on bar cochains

The cochains form an associative graded differential algebra. Here
the extension of scalars is identified with the entire normalized
complex over the new field before taking cycles or boundaries.
-/

namespace CharTwo
noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace Bar.Change
variable {K V L W : Type} [Field K] [Field L] [Algebra K L] [NonUnitalRing V] [Module K V]
    [NonUnitalRing W] [Module L W] (j : Change K L V W) [Module.Finite K V]

private theorem tensor_lift {R S : Type} [Ring R] [Algebra K R] [Ring S] [Algebra L S]
    (i : R →+* S) (h : ∀ c, i (algebraMap K R c) = algebraMap L S (algebraMap K L c)) :
    ∃ e : L ⊗[K] R →ₐ[L] S, ∀ c x, e (c ⊗ₜ[K] x) = c • i x := by
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let p : R →ₐ[K] S := { __ := i, commutes' := h }
  have hp : ∀ c x, Commute ((Algebra.ofId L S) c) (p x) := fun c x => Algebra.commutes c (i x)
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId L S) p hp,fun c x => ?_⟩
  rw [Algebra.TensorProduct.lift_tmul,Algebra.smul_def]
  rfl

def changeDGA : L ⊗[K] Cochain K V →ₐ[L] Cochain L W :=
  (tensor_lift j.cochain j.cochain_scalar).choose

theorem changeDGA_tmul (c : L) (f : Cochain K V) :
    j.changeDGA (c ⊗ₜ[K] f) = c • j.cochain f :=
  (tensor_lift j.cochain j.cochain_scalar).choose_spec c f

namespace Semilinear
variable {j} (h : j.Semilinear)

theorem coeff_tensor (u : L →ₗ[K] K) (x : L ⊗[K] Cochain K V) :
    h.coeff u (j.changeDGA x) = CharTwo.slice u x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c f => rw [j.changeDGA_tmul,h.coeff_smul,slice_tmul]

include h in
theorem changeDGA_bijective : Function.Bijective j.changeDGA := by
  constructor
  · intro x y hxy
    apply CharTwo.slice_ext
    intro u
    rw [← h.coeff_tensor,← h.coeff_tensor,hxy]
  intro g
  obtain ⟨s,hs⟩ := h.expand g
  refine ⟨∑ i ∈ s, Scalar.basis K L i ⊗ₜ[K] h.coeff ((Scalar.basis K L).coord i) g,?_⟩
  simp only [map_sum,j.changeDGA_tmul,hs]

def dgaEquiv : L ⊗[K] Cochain K V ≃ₐ[L] Cochain L W :=
  AlgEquiv.ofBijective j.changeDGA h.changeDGA_bijective

theorem dgaEquiv_tmul (c : L) (f : Cochain K V) :
    h.dgaEquiv (c ⊗ₜ[K] f) = c • j.cochain f := j.changeDGA_tmul c f

theorem dgaEquiv_part (n : ℕ) (x : L ⊗[K] Cochain K V) :
    h.dgaEquiv ((part K V n).baseChange L x) = part L W n (h.dgaEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c f =>
    rw [LinearMap.baseChange_tmul,h.dgaEquiv_tmul,h.dgaEquiv_tmul,map_smul,j.cochain_part]

theorem dgaEquiv_d [IsScalarTower K V V] [SMulCommClass K V V]
    [IsScalarTower L W W] [SMulCommClass L W W] (x : L ⊗[K] Cochain K V) :
    h.dgaEquiv ((d K V).baseChange L x) = d L W (h.dgaEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c f =>
    rw [LinearMap.baseChange_tmul,h.dgaEquiv_tmul,h.dgaEquiv_tmul,map_smul,j.cochain_d]

end Semilinear
end Bar.Change

namespace AffineGroup
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

attribute [local instance] finiteAug

def extendBar : L ⊗[K] Bar.Cochain K G.Aug ≃ₐ[L] Bar.Cochain L (G.extendField L).Aug :=
  (G.barChange_semilinear L).dgaEquiv

theorem extendBar_tmul (c : L) (f : Bar.Cochain K G.Aug) :
    G.extendBar L (c ⊗ₜ[K] f) = c • G.scalarBar L f :=
  (G.barChange_semilinear L).dgaEquiv_tmul c f

theorem extendBar_part (n : ℕ) (x : L ⊗[K] Bar.Cochain K G.Aug) :
    G.extendBar L ((Bar.part K G.Aug n).baseChange L x) =
      Bar.part L (G.extendField L).Aug n (G.extendBar L x) :=
  (G.barChange_semilinear L).dgaEquiv_part n x

theorem extendBar_d (x : L ⊗[K] Bar.Cochain K G.Aug) :
    G.extendBar L ((Bar.d K G.Aug).baseChange L x) =
      Bar.d L (G.extendField L).Aug (G.extendBar L x) :=
  (G.barChange_semilinear L).dgaEquiv_d x

end AffineGroup
end
end CharTwo
