import CharTwo.SymbolOrbitRanksCascade
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.Index

/-! # Reduction modulo two on integral lattices and its index -/

noncomputable section
namespace CharTwo.OrbitLattice
set_option autoImplicit false

def reduceLinear (ι : Type) : (ι → ℤ) →ₗ[ℤ] (ι → ZMod 2) :=
  LinearMap.pi fun i => (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.proj i)

theorem reduceLinear_apply {ι : Type} (x : ι → ℤ) : reduceLinear ι x = reduce x := rfl

variable (M : Type) [AddCommGroup M]

def doubles : Submodule ℤ M := LinearMap.range ((LinearMap.id : M →ₗ[ℤ] M) + LinearMap.id)

theorem mem_doubles (x : M) : x ∈ doubles M ↔ ∃ y : M, x = y + y :=
  exists_congr fun _ => eq_comm

theorem index_mul (P Q : Submodule ℤ M) (h : P ≤ Q) :
    Nat.card (Q ⧸ P.comap Q.subtype) * Nat.card (M ⧸ Q) = Nat.card (M ⧸ P) :=
  AddSubgroup.relIndex_mul_index (H := P.toAddSubgroup) (K := Q.toAddSubgroup) h

/-- Reduction in any integral basis has kernel twice the lattice. -/
def reduceEquiv {ι : Type} (e : M ≃ₗ[ℤ] (ι → ℤ)) :
    (M ⧸ doubles M) ≃ₗ[ℤ] (ι → ZMod 2) := by
  let q := (reduceLinear ι).comp e.toLinearMap
  have hq : Function.Surjective q := reduce_surjective.comp e.surjective
  have hk : LinearMap.ker q = doubles M := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.comp_apply,reduceLinear_apply,reduce_zero,mem_doubles]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨z,e.injective (by rw [map_add]; exact hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨e y,map_add e _ _⟩
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans (q.quotKerEquivOfSurjective hq)

theorem reduceEquiv_mk {ι : Type} (e : M ≃ₗ[ℤ] (ι → ℤ)) (x : M) :
    reduceEquiv M e (Submodule.Quotient.mk x) = reduce (e x) := rfl

theorem doubles_index [Module.Finite ℤ M] [Module.Free ℤ M] :
    Nat.card (M ⧸ doubles M) = 2 ^ Module.finrank ℤ M := by
  rw [Nat.card_congr (reduceEquiv M (Module.finBasis ℤ M).equivFun).toEquiv,Nat.card_fun,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,Fintype.card_fin]

end CharTwo.OrbitLattice
