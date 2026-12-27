import PhaseTwo.ManuscriptD
import PhaseTwo.DRelative
import PhaseTwo.DScheme
import PhaseTwo.RepDStable
import PhaseTwo.DLineTest

/-! # The refinements following Theorem D

These use the same candidate point map as the theorem, any right
inverse of that map, and any fixed dimension of the affine factor.
-/
namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.ConstantRees CharTwo.Extension.Integration
open CharTwo.ExtensionA204.ChowObstruction
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Criteria
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [IsAlgClosed K]

structure Refinements (red : G.Reductive) : Prop where
  frobenius : ∀ (f : Null G → {g : G.Point K // g ^ 2 = 1}),
    IntegrationEquivariant f → IntegratesGroups f →
    (∀ x : Null G, (coneEval x.val x.property).comp (after_exp red) =
      (involutionEval (f x).val (f x).property).comp (Relative.pull K G.Involutions)) ∧
    ∀ i, Function.RightInverse i f → ∀ y,
      (involutionEval y.val y.property).comp (after_psi red) =
        (coneEval (i y).val (i y).property).comp (Relative.pull K G.Cone)
  point : ∀ x : Null G, (∀ t, DLine.FixesAt red x t) ↔ FixesKernelAt red x
  affine : ∀ j : ℕ, AbstractVarietyIso K G ↔
    Nonempty (MvPolynomial (Fin j) G.Involutions ≃ₐ[K] MvPolynomial (Fin j) G.Cone)
  normalized : ∀ (x : Null G) (j : ℕ),
    letI := coord_domain red x
    letI := group_domain red x
    OrbitAbstract red x ↔
      Nonempty
        (MvPolynomial (Fin j) (integralClosure (GroupCoord red x) (FractionRing (GroupCoord red x))) ≃ₐ[K]
         MvPolynomial (Fin j) (integralClosure (Coord x.property) (FractionRing (Coord x.property))))

theorem refinements (red : G.Reductive) : Refinements red := by
  refine ⟨?_,DLine.all_scalars red,fun j => (theoremD_field red).symm.trans
    (theoremD_scheme_affine red j),orbit_affine_space red⟩
  intro f he hl
  rw [(integration_characterization red f).mp ⟨he,hl⟩]
  refine ⟨frobenius_exp red,?_⟩
  intro i hi y
  have hiy : i y = psiPoint red y := by
    apply (expEquiv red).injective
    exact (hi y).trans (expPoint_psiPoint red y).symm
  rw [hiy]
  exact frobenius_psi red y

end
end PhaseTwo.Manuscript
