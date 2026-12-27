import CharTwo.SymbolPGLCentralCharacter
import CharTwo.SymbolPGLLinearPlane

/-!
# The natural SL₂ module in degree one

In order v,u the action on the two basis elements has exactly the
columns of the given determinant-one matrix. The matrix formula
is an identity of coactions, so also holds over every test ring.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
open scoped TensorProduct
variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

abbrev standard : Fin 2 → SLUntwisted K := ![untwisted K (X 1),untwisted K (X 0)]

theorem standard_degree (i : Fin 2) :
    standard K i ∈ Untwist.sub ((S K).FirstExtq 1) := by
  fin_cases i
  · exact (index_one_nonfixed K 1).1
  · exact (index_one_nonfixed K 0).1

theorem standard_basis (x : SLUntwisted K) (hx : x ∈ Untwist.sub ((S K).FirstExtq 1)) :
    ∃! a : Fin 2 → K, x = a 0 • standard K 0 + a 1 • standard K 1 := by
  obtain ⟨p,rfl⟩ := (untwisted K).surjective x
  have h (a : K) :
      untwisted K (algebraMap K (P K) (a^2)) = algebraMap K (SLUntwisted K) a := by
    change Untwist.of K _ (SL2.cohomology K (algebraMap K (P K) (a^2))) = _
    rw [AlgEquiv.commutes,Untwist.algebraMap_eq]
  exact LinearPlane.basis (untwisted K) h ((SL2.cohomology_degree K 1 p).mp hx)

theorem untwisted_coaction (i : Fin 2) :
    (slUntwist K).ρ (untwisted K (X i)) =
      untwisted K (X 0) ⊗ₜ[K] coefficient K i 0 + untwisted K (X 1) ⊗ₜ[K] coefficient K i 1 :=
  Pair.coefficients _ _ _ _ (coefficient K i 0) (coefficient K i 1)
    ((S K).separating_of_smooth (SL2.reductive K).smooth)
    (Pair.untwist (S K).extAction (slGenerator K i) (slGenerator K 0) (slGenerator K 1)
      (coefficient K i 0) (coefficient K i 1) (SL2.reductive K).smooth
      (((S K).extAction.frobenius_factor_iff (SL2.reductive K).smooth).mpr
        ((S K).extAction_frobenius (SL2.reductive K).smooth))
      (fun g => conjugate_generator K g i))

theorem standard_coaction (i : Fin 2) :
    (slUntwist K).ρ (standard K i) =
      ∑ j : Fin 2, standard K j ⊗ₜ[K] SL2.entry K j i := by
  rw [Fin.sum_univ_two,add_comm]
  fin_cases i
  · exact untwisted_coaction K 1
  · exact untwisted_coaction K 0

theorem standard_matrix {R : Type} [CommRing R] [Algebra K R] (g : (S K).Point R)
    (i : Fin 2) :
    (slUntwist K).rep.onTest R g ((1:R) ⊗ₜ[K] standard K i) =
      ∑ j : Fin 2, SL2.points K R g j i ⊗ₜ[K] standard K j := by
  rw [Representation.onTest_tmul,one_smul]
  change Representation.specialize g.eval.toLinearMap ((slUntwist K).ρ (standard K i)) = _
  rw [standard_coaction,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

end
end CharTwo.PGL2
