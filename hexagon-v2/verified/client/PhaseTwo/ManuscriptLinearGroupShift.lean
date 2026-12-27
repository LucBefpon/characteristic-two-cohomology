import PhaseTwo.ManuscriptLinearGroupSmooth
import CharTwo.LocalUnipotentFlag
import CharTwo.LocalGeometricGroup
import CharTwo.VertexUnipotent

/-! # Fixed subspaces for the natural representation of GLₙ -/
namespace PhaseTwo.ManuscriptLinearGroup
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Chart MvPolynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

variable (K : Type) [Field K] (n : ℕ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

def standard (L : Type) [Field L] [Algebra K L] :
    Symbol.Action L ((group K n).Point L) (Fin n → L) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Units.coeHom _).comp (points K n L).toMonoidHom)

variable {L : Type} [Field L] [Algebra K L]

theorem standard_apply (x : (group K n).Point L) :
    standard K n L x = Matrix.toLinAlgEquiv' (points K n L x).val := rfl

theorem standard_inj : Function.Injective (standard K n L) := by
  intro x y he
  rw [standard_apply,standard_apply] at he
  exact (points K n L).injective (Units.ext (Matrix.toLinAlgEquiv'.injective he))

/-- A scalar shift makes any matrix invertible over an infinite field. -/
theorem shifted [Infinite L] (Y : Module.End L (Fin n → L)) :
    ∃ (t : L) (g : (group K n).Point L), standard K n L g = t • 1 - Y := by
  let M := Matrix.toLinAlgEquiv'.symm Y
  obtain ⟨t,ht⟩ := M.charpoly.roots.toFinset.finite_toSet.exists_notMem
  have hd : (Matrix.scalar (Fin n) t - M).det ≠ 0 := by
    rw [← Matrix.eval_charpoly]
    exact fun he => ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots M.charpoly_monic.ne_zero).mpr he))
  let u := Matrix.nonsingInvUnit _ (isUnit_iff_ne_zero.mpr hd)
  refine ⟨t,(points K n L).symm u,?_⟩
  rw [standard_apply,MulEquiv.apply_symm_apply]
  change Matrix.toLinAlgEquiv' (Matrix.scalar (Fin n) t - M) = _
  have hs : Matrix.scalar (Fin n) t = t • (1 : Matrix (Fin n) (Fin n) L) := by
    ext i j
    simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  rw [hs,map_sub,map_smul,map_one,AlgEquiv.apply_symm_apply]

theorem uniform [CharP L 2] :
    ∃ e : ℕ, ∀ g : (group K n).Point L, (∃ k : ℕ, g^(2^k : ℕ) = 1) → g^(2^e : ℕ) = 1 := by
  obtain ⟨e,he⟩ := Vertex.unipotent_exponent (group L n)
  let u := (points K n L).trans (points L n L).symm
  refine ⟨e,fun g ⟨k,hk⟩ => u.injective ?_⟩
  rw [map_pow,map_one]
  exact he _ ⟨k,by rw [← map_pow,hk,map_one]⟩

end
end PhaseTwo.ManuscriptLinearGroup
