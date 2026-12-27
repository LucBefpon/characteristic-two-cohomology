import TFBridgeLine
import SpinAxisTangent

/-!
# Comparing the multiplicative, infinitesimal and scheme-theoretic axes
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptOrbit
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {n : ℕ} {alt : Bool}
    {π : G.Hom (special K n alt)} {a : Axis π} {F : G.Flag}

/-- The existing Clifford entry reads the entire dual-number parameter. -/
theorem jet_surjective (e : Identification a) :
    Function.Surjective (a.point (unitJet K) (unitJet_sq K)).eval := by
  intro p
  refine ⟨algebraMap K A (residue K p) + (e.entry - 1) * algebraMap K A (DualTest.slope K K p),?_⟩
  rw [map_add,map_mul,map_sub,map_one,AlgHom.commutes,AlgHom.commutes,e.entry_axis,
    unitJet,add_sub_cancel_left]
  exact (dual_expand p).symm

/-- An explicit coordinate isomorphism for the actual scheme kernel. -/
def kernel_equiv (e : Identification a) :
    (SchemeKernel.equations π).Coord ≃ₐ[K] DualRing K :=
  (Ideal.quotientEquivAlgOfEq K (show (SchemeKernel.equations π).ideal =
    RingHom.ker (a.point (unitJet K) (unitJet_sq K)).eval from (jet_ideal a).symm)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (jet_surjective e))

theorem kernel_equiv_apply (e : Identification a) (f : A) :
    kernel_equiv e ((SchemeKernel.equations π).π f) =
      (a.point (unitJet K) (unitJet_sq K)).eval f := by
  change kernel_equiv e (Ideal.Quotient.mk _ f) = _
  rw [kernel_equiv,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

theorem kernel_scalar (e : Identification a) (x : G.Point R) :
    π.point x = 1 ↔ ∃! s : R, s^2 = 1 ∧
      (e.equiv R x).val = algebraMap R (Clifford.algebra n alt R) s := by
  have test (s : R) (hs : s^2 = 1) :
      (e.equiv R x).val = algebraMap R (Clifford.algebra n alt R) s ↔ x = a.point s hs := by
    rw [← e.scalar hs,Subtype.val_injective.eq_iff,(e.equiv R).injective.eq_iff]
  constructor
  · intro hx
    obtain ⟨s,hs,he⟩ := (a.kernel x).mp hx
    refine ⟨s,⟨hs,(test s hs).mpr he.symm⟩,?_⟩
    rintro t ⟨ht,h⟩
    have hh := he.trans ((test t ht).mp h)
    rw [← e.entry_axis ht,← e.entry_axis hs,hh]
  rintro ⟨s,⟨hs,h⟩,_⟩
  exact (a.kernel x).mpr ⟨s,hs,((test s hs).mp h).symm⟩

variable [IsAlgClosed K] (w : F.P ≃ₗ[ℤ] F.P)

/-- The tangent test is sufficient here because the marked jet detects
the full kernel ideal. This implication would fail for thicker kernels. -/
theorem line_iff (a : Axis π) :
    a.line ∈ LieTranslation.minus π F w ↔
      RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
        (SchemeKernel.equations π).ideal := by
  rw [LieTranslation.step_minus,a.line_step,SpringerDifferenceTorus.intersection,
    jet_ideal,sup_le_iff]
  exact and_iff_right le_rfl

theorem lie_iff (a : Axis π) :
    LieTranslation.minus π F w = π.tangent.ker ↔
      RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
        (SchemeKernel.equations π).ideal := by
  rw [← line_iff w a]
  constructor
  · intro h
    rw [h]
    exact a.line_killed
  intro h
  apply le_antisymm LieTranslation.minus_kernel
  intro x hx
  obtain ⟨s,rfl⟩ := (a.kernel_line x).mp hx
  exact Submodule.smul_mem _ _ h

theorem scalar_test (e : Identification a)
    (h : RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
      (SchemeKernel.equations π).ideal) (x : G.Point R) :
    x ∈ Translation.minus π F w R ↔ ∃! s : R, s^2 = 1 ∧
      (e.equiv R x).val = algebraMap R (Clifford.algebra n alt R) s := by
  rw [(minus_eq_iff π w).mpr h R,MonoidHom.mem_ker,kernel_scalar e]

#print axioms jet_surjective
#print axioms kernel_equiv
#print axioms kernel_equiv_apply
#print axioms kernel_scalar
#print axioms line_iff
#print axioms lie_iff
#print axioms scalar_test
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
