import PhaseTwo.ManuscriptPicardBruhatOrbit

/-!
# Moving an open set in the upper radical off the simple walls
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace Bruhat

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {η θ : F.Y} {x y n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {i : d.roots}

variable [IsAlgClosed K]
open MvPolynomial

theorem all_nonzero {ι : Type} [Fintype ι] {q : MvPolynomial ι K} (hq : q ≠ 0) :
    ∃ t : ι → K, MvPolynomial.aeval t q ≠ 0 ∧ ∀ j, t j ≠ 0 := by
  have he : (∏ j : ι, MvPolynomial.X j) * q ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => MvPolynomial.X_ne_zero j) hq
  by_contra! hn
  apply he
  apply CharTwo.Projective.test_zero K
  intro f
  let t := f ∘ MvPolynomial.X
  have hf : f = MvPolynomial.aeval t := MvPolynomial.aeval_unique f
  rw [hf,map_mul,map_prod]
  simp only [MvPolynomial.aeval_X]
  by_cases h : MvPolynomial.aeval t q = 0
  · rw [h,mul_zero]
  obtain ⟨j,hj⟩ := hn t h
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hj,zero_mul]

theorem regular_patch (g : Geometry d) (c : OppositeCharts d)
    (hx : x ∈ F.T.rising d.twiceRho) {f : A} (hf : x.eval f ≠ 0) :
    ∃ y : G.Point K, Regular c y ∧ y.eval f ≠ 0 := by
  have hn : c.right.patch.eval f ≠ 0 := by
    intro he
    apply hf
    have h := congrArg (fun y => y.eval f) (c.right.covers _ hx)
    rw [patch_eval,he,map_zero] at h
    exact h.symm
  obtain ⟨t,ht,hm⟩ := all_nonzero hn
  refine ⟨_,⟨c.right.word.mem t,?_⟩,ht⟩
  intro j hj
  rw [c.right.evaluate (c.up_min g) (c.up_simple g hj)]
  exact hm j

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
