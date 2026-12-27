import PhaseTwo.ManuscriptSpringerGround
import PhaseTwo.KernelFieldDerivation

/-!
# Reading coefficients modulo an intermediate field
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

namespace Descent
open Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

variable (ℓ : L →ₗ[D] L) (hℓ : ℓ 1 = 0)

theorem detect (x : L) (h : ∀ f : L →ₗ[D] L, f 1 = 0 → f x = 0) : x ∈ D := by
  obtain ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one D (one_ne_zero : (1:L) ≠ 0)
  let f := LinearMap.id (R := D) (M := L) - (Algebra.linearMap D L).comp π
  have h1 : f 1 = 0 := by
    change (1:L) - algebraMap D L (π 1) = 0
    rw [hπ,map_one,sub_self]
  have hx : x = algebraMap D L (π x) := sub_eq_zero.mp (h f h1)
  exact hx.symm ▸ (show algebraMap D L (π x) ∈ D from (π x).property)

theorem scalar {x : L} (hx : x ∈ D) (z : L) : ℓ (x*z) = x*ℓ z :=
  map_smul ℓ (⟨x,hx⟩ : D) z

include hℓ in
theorem erase {x : L} (hx : x ∈ D) : ℓ x = 0 := by
  simpa only [mul_one,hℓ,mul_zero] using scalar ℓ hx 1

include hℓ in
theorem derivative {f g : L[X]} (hn : 0 < n)
    (hf : ∀ i < n, f.coeff i ∈ D) (hg : ∀ i < n, g.coeff i ∈ D) :
    ℓ ((f*g).coeff n) = f.coeff 0 * ℓ (g.coeff n) + g.coeff 0 * ℓ (f.coeff n) := by
  have hd : (n,0) ∈ Finset.antidiagonal n := by simp
  rw [coeff_mul,map_sum,← Finset.add_sum_erase _ _ hd,Finset.sum_eq_single (0,n)]
  · rw [add_comm,mul_comm (f.coeff n),scalar ℓ (hg _ hn),scalar ℓ (hf _ hn)]
  · rintro ⟨i,j⟩ hij he
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hij
    simp only [Finset.mem_antidiagonal] at hs
    simp only [ne_eq,Prod.mk.injEq] at hne he
    exact erase ℓ hℓ (D.mul_mem (hf _ (by omega)) (hg _ (by omega)))
  · exact fun h => (h (by simp [hn.ne,hn.ne'])).elim

end Descent

end
end PhaseTwo.ManuscriptSpringer
