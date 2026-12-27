import PhaseTwo.GaloisProjectionEquivariant
import PhaseTwo.GaloisProjectionSubmodule

/-! # The algebra of height-preserving equivariant endomorphisms -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
    (X : G.AlgebraAction R) (J : ℤ → Submodule K R)

/-- Height is the only grading imposed on this commutant. -/
def endomorphisms : Subalgebra K (Module.End K R) where
  carrier := {T | X.rep.Intertwines X.rep T ∧ ∀ m x, x ∈ J m → T x ∈ J m}
  zero_mem' := by
    constructor
    · apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
      intro v x
      rw [LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
    exact fun m _ _ => (J m).zero_mem
  one_mem' := ⟨(Bar.FiniteGroup.intertwines_all _ _ _).mpr fun _ _ => rfl,fun _ _ h => h⟩
  add_mem' {u v} hu hv := by
    constructor
    · apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
      intro w x
      rw [LinearMap.add_apply,map_add,(Bar.FiniteGroup.intertwines_all _ _ _).mp hu.1,
        (Bar.FiniteGroup.intertwines_all _ _ _).mp hv.1,LinearMap.add_apply]
    exact fun m x h => (J m).add_mem (hu.2 m x h) (hv.2 m x h)
  mul_mem' {u v} hu hv := by
    constructor
    · apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
      intro w x
      change X.rep.action w (u (v x)) = u (v (X.rep.action w x))
      rw [(Bar.FiniteGroup.intertwines_all _ _ _).mp hu.1,
        (Bar.FiniteGroup.intertwines_all _ _ _).mp hv.1]
    exact fun m x h => hu.2 m _ (hv.2 m x h)
  algebraMap_mem' c := by
    constructor
    · apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
      intro w x
      exact map_smul (X.rep.action w) c x
    exact fun m _ h => (J m).smul_mem c h

theorem mem_endomorphisms (T : Module.End K R) :
    T ∈ endomorphisms X J ↔ X.rep.Intertwines X.rep T ∧ (∀ m x, x ∈ J m → T x ∈ J m) :=
  Iff.rfl

open HeightField
variable (E : Type) [Field E] [Algebra K E]

theorem tensor_end (T : Module.End K R) (z : R ⊗[K] A) :
    Scalar.tensor K E R A (TensorProduct.map T LinearMap.id z) =
      TensorProduct.map (T.baseChange E) LinearMap.id (Scalar.tensor K E R A z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul r a => rw [TensorProduct.map_tmul,Scalar.tensor_tmul,Scalar.tensor_tmul,
      TensorProduct.map_tmul,LinearMap.baseChange_tmul]; rfl

theorem scalar_iff (T : Module.End K R) :
    (action E X).rep.Intertwines (action E X).rep (T.baseChange E) ↔ X.rep.Intertwines X.rep T := by
  refine ⟨GaloisProjection.reflect_equivariant X,?_⟩
  intro h x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul c x =>
    rw [← Scalar.smul_one,map_smul,map_smul,map_smul,map_smul,LinearMap.baseChange_tmul]
    have he : X.ρ (T x) = TensorProduct.map T LinearMap.id (X.ρ x) := h x
    change c • rho E X ((1:E) ⊗ₜ[K] T x) =
      c • TensorProduct.map (T.baseChange E) LinearMap.id (rho E X ((1:E) ⊗ₜ[K] x))
    rw [rho_one,rho_one,he,tensor_end]

end
end PhaseTwo.WeightBlock
