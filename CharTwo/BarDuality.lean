import CharTwo.BarComodule
import CharTwo.BarCoinduced

/-!
# The equivalence with modules over the dual algebra

A basis expansion reconstructs the comodule from the algebra action.
The extension property is then transferred along the correspondence
between equivariant and linear maps.
-/

namespace CharTwo.Bar.FiniteGroup
noncomputable section
open scoped TensorProduct
open AffineGroup
variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (G : AffineGroup K A) [Module.Finite K A]

/-- Matrix coefficients of a representation of the dual algebra. -/
def coact (R : G.Dual →ₐ[K] Module.End K M) : M →ₗ[K] M ⊗[K] A :=
  let b := Module.finBasis K A
  ∑ i, ((TensorProduct.mk K M A).flip (b i)).comp (R (Dual.ofLin G (b.dualBasis i)))

theorem coact_apply (R : G.Dual →ₐ[K] Module.End K M) (m : M) :
    coact G R m = ∑ i, R (Dual.ofLin G ((Module.finBasis K A).dualBasis i)) m ⊗ₜ[K]
      (Module.finBasis K A i) := by
  simp only [coact, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]

theorem slice_coact (R : G.Dual →ₐ[K] Module.End K M) (u : G.Dual) (m : M) :
    slice u.lin (coact G R m) = R u m := by
  let b := Module.finBasis K A
  have hu : (∑ i, u.lin (b i) • Dual.ofLin G (b.dualBasis i)) = u := by
    apply (Dual.equiv G).injective
    rw [map_sum]
    simp only [map_smul]
    change (∑ i, u.lin (b i) • b.dualBasis i) = u.lin
    simpa only [Module.Basis.dualBasis_repr] using b.dualBasis.sum_repr u.lin
  rw [coact_apply, map_sum]
  calc
    _ = R (∑ i, u.lin (b i) • Dual.ofLin G (b.dualBasis i)) m := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, slice_simple, b]
    _ = _ := by rw [hu]

/-- Turn every action into a rational representation. -/
def ofAction (R : G.Dual →ₐ[K] Module.End K M) : Comodule G M where
  coact := coact G R
  counit m := by
    rw [← Dual.lin_one (G := G), slice_coact, map_one]
    rfl
  coassoc m := by
    apply slice_separates
    intro v
    apply slice_separates
    intro u
    let x := Dual.ofLin G u
    let y := Dual.ofLin G v
    change slice x.lin (slice y.lin _) = slice x.lin (slice y.lin _)
    rw [slice_map, slice_coact, slice_coact, slice_coproduct, slice_coact, map_mul]
    rfl

@[simp] theorem action_ofAction (R : G.Dual →ₐ[K] Module.End K M) :
    (ofAction G R).action = R :=
  AlgHom.ext fun u => LinearMap.ext fun m => slice_coact G R u m

@[simp] theorem ofAction_action (X : Comodule G M) : ofAction G X.action = X := by
  apply Comodule.ext
  intro m
  apply slice_separates
  intro u
  exact slice_coact G X.action (Dual.ofLin G u) m

/-- No finiteness hypothesis is placed on the underlying vector space. -/
def actionEquiv : Comodule G M ≃ (G.Dual →ₐ[K] Module.End K M) where
  toFun := Comodule.action
  invFun := ofAction G
  left_inv := ofAction_action G
  right_inv := action_ofAction G

/-- The comodule of a given module over the dual algebra. -/
def ofModule (M : Type) [AddCommGroup M] [Module K M] [Module G.Dual M]
    [IsScalarTower K G.Dual M] : Comodule G M :=
  ofAction G (Algebra.lsmul K K M)

section
variable [Module G.Dual M] [IsScalarTower K G.Dual M]

@[simp] theorem ofModule_action (u : G.Dual) (m : M) :
    (ofModule G M).action u m = u • m := by
  rw [ofModule, action_ofAction, Algebra.lsmul_apply]

theorem equivariant [Module G.Dual N] [IsScalarTower K G.Dual N] (T : M →ₗ[G.Dual] N) :
    (ofModule G M).Intertwines (ofModule G N) (T.restrictScalars K) := by
  rw [Comodule.intertwines_iff]
  intro u m
  rw [ofModule_action, ofModule_action]
  exact (T.map_smul u m).symm

theorem equivariant_iff [Module G.Dual N] [IsScalarTower K G.Dual N] (T : M →ₗ[K] N) :
    (ofModule G M).Intertwines (ofModule G N) T ↔
    ∃ F : M →ₗ[G.Dual] N, F.restrictScalars K = T := by
  constructor
  · intro h
    rw [Comodule.intertwines_iff] at h
    refine ⟨{ toFun := T, map_add' := map_add T, map_smul' := ?_ }, rfl⟩
    intro u m
    change T (u • m) = u • T m
    simpa only [ofModule_action] using (h u m).symm
  · rintro ⟨F, rfl⟩
    exact equivariant G F

end

/-- The injectivity condition in the category of rational representations. -/
def IsInjective (X : Comodule G M) : Prop :=
  ∀ {U W : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (Y : Comodule G U) (Z : Comodule G W) (j : U →ₗ[K] W), Y.Intertwines Z j →
    Function.Injective j → ∀ f : U →ₗ[K] M, Y.Intertwines X f →
      ∃ g : W →ₗ[K] M, Z.Intertwines X g ∧ g.comp j = f

/-- The extension property against every comodule monomorphism follows
from the module extension property. -/
theorem injective_of_module [Module G.Dual M] [IsScalarTower K G.Dual M]
    (h : IsInjectiveModule G.Dual M) : IsInjective G (ofModule G M) := by
  intro U W _ _ _ _ Y Z j hj hj' f hf
  let : Module G.Dual U := Module.compHom U Y.action.toRingHom
  let : Module G.Dual W := Module.compHom W Z.action.toRingHom
  let : IsScalarTower K G.Dual W :=
    IsScalarTower.of_algebraMap_smul fun c w =>
      show Z.action (algebraMap K G.Dual c) w = c • w by rw [Z.action.commutes]; rfl
  rw [Comodule.intertwines_iff] at hj hf
  let J : U →ₗ[G.Dual] W := {
    toFun := j
    map_add' := map_add j
    map_smul' := fun u x => (hj u x).symm }
  let F : U →ₗ[G.Dual] M := {
    toFun := f
    map_add' := map_add f
    map_smul' := fun u x => by
      change f (Y.action u x) = u • f x
      simpa only [ofModule_action] using (hf u x).symm }
  obtain ⟨T, hT⟩ := h J hj' F
  refine ⟨T.restrictScalars K, ?_, LinearMap.ext fun x => LinearMap.congr_fun hT x⟩
  rw [Comodule.intertwines_iff]
  intro u w
  rw [ofModule_action]
  exact (map_smul T u w).symm

end
end CharTwo.Bar.FiniteGroup
