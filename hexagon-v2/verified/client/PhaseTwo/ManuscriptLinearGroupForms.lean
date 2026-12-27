import PhaseTwo.ManuscriptLinearGroupNatural

/-! # Conjugation-stable matrix coordinates at the identity -/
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

abbrev EndMat := Matrix (Fin n) (Fin n) K

theorem expand (f : Module.Dual K (EndMat K n)) (Y : EndMat K n) :
    (∑ i, ∑ j, f (Matrix.single i j 1) * Y i j) = f Y := by
  have h : ∑ i, ∑ j, Y i j • Matrix.single i j (1 : K) = Y := by
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact (Matrix.matrix_eq_sum_single Y).symm
  calc
    _ = f (∑ i, ∑ j, Y i j • Matrix.single i j (1 : K)) := by
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = f Y := congrArg f h

/-- Extend a matrix linear form from the tangent space by evaluating it at M − I. -/
def linearForm : Module.Dual K (EndMat K n) →ₗ[K] Coord K n where
  toFun f := ∑ i, ∑ j, f (Matrix.single i j 1) • (group K n).centered (entry K n i j)
  map_add' _ _ := by simp only [LinearMap.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [LinearMap.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
    RingHom.id_apply]

theorem linearForm_apply (f : Module.Dual K (EndMat K n)) :
    linearForm K n f = ∑ i, ∑ j, f (Matrix.single i j 1) •
      (group K n).centered (entry K n i j) := rfl

theorem linearForm_eval (f : Module.Dual K (EndMat K n)) (g : (group K n).Point K) :
    g.eval (linearForm K n f) = f ((points K n K g).val - 1) := by
  rw [linearForm_apply,← expand]
  simp only [map_sum,map_smul,smul_eq_mul,centered_apply,map_sub,AlgHom.commutes,
    Algebra.algebraMap_self_apply,counit_entry,Matrix.sub_apply,points_entry]

theorem linearForm_jet (f : Module.Dual K (EndMat K n)) (x : (group K n).lie) :
    (group K n).jetCovector (linearForm K n f) x = f (lieEquiv K n x) := by
  rw [linearForm_apply,← expand]
  simp only [map_sum,map_smul,jetCovector_centered,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,jetCovector_apply,lie_apply]

theorem linearForm_inverse :
    Function.Bijective ((group K n).jetCovector.comp (linearForm K n)) := by
  constructor
  · intro f g he
    apply LinearMap.ext
    intro Y
    obtain ⟨x,rfl⟩ := (lieEquiv K n).surjective Y
    rw [← linearForm_jet,← linearForm_jet]
    exact LinearMap.congr_fun he x
  intro f
  refine ⟨f.comp (lieEquiv K n).symm.toLinearMap,?_⟩
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,linearForm_jet,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

end
end PhaseTwo.ManuscriptLinearGroup
