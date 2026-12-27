import PhaseTwo.OrbitFieldGradedLocalCoefficients
import PhaseTwo.SplitFieldFinite

/-! # Defining a map from finitely many coefficients over any algebraic field -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open HeightField
variable (v : L ⊗[K] A →ₐ[L] L ⊗[K] B) (D : IntermediateField K L)

def scope : Subalgebra K A where
  carrier := {x | Defined D (v ((1:L) ⊗ₜ[K] x))}
  add_mem' {x y} hx hy := by
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [TensorProduct.tmul_add,map_add,map_add,ha,hb]⟩
  mul_mem' {x y} hx hy := by
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a*b,?_⟩
    have hm : (1:L) ⊗ₜ[K] (x*y) = ((1:L) ⊗ₜ[K] x) * ((1:L) ⊗ₜ[K] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    rw [hm,map_mul,map_mul,ha,hb]
  algebraMap_mem' c := by
    refine ⟨(1:D) ⊗ₜ[K] (algebraMap K B c),?_⟩
    rw [up_one]
    change v (Scalar.incl K L A (algebraMap K A c)) = Scalar.incl K L B (algebraMap K B c)
    rw [(Scalar.Extends.original K L A).scalar,(Scalar.Extends.original K L B).scalar,
      AlgHom.commutes]

theorem scope_top (hs : scope v D = ⊤) :
    ∃ u : D ⊗[K] A →ₐ[D] D ⊗[K] B, ∀ x, v (up K D L _ x) = up K D L _ (u x) := by
  apply restrict_exists
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,map_add,map_add,ha,hb]⟩
  | tmul c x =>
    obtain ⟨a,ha⟩ := (show Defined D (v ((1:L) ⊗ₜ[K] x)) from
      (show x ∈ scope v D by rw [hs]; trivial))
    refine ⟨c • a,?_⟩
    rw [← Scalar.smul_one,ground_scale up_extends,up_one,map_smul,ha,ground_scale up_extends]

theorem scope_finite [Algebra.FiniteType K A]
    (h : ∀ x, Defined D (v ((1:L) ⊗ₜ[K] x))) :
    ∃ S : Finset L, (∀ c ∈ S, c ∈ D) ∧
      ∀ F : IntermediateField K L, (∀ c ∈ S, c ∈ F) → scope v F = ⊤ := by
  obtain ⟨T,hT⟩ := Algebra.FiniteType.out (R := K) (A := A)
  obtain ⟨S,hS,hs⟩ := family (S := T) (fun x => v ((1:L) ⊗ₜ[K] x)) (fun x _ => h x)
  refine ⟨S,hS,fun F hf => top_unique ?_⟩
  rw [← hT]
  exact Algebra.adjoin_le (fun i hi => hs F hf i hi)

end
end PhaseTwo.OrbitFieldGradedLocal
