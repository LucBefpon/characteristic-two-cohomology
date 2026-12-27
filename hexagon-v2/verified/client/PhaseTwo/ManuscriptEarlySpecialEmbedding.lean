import CharTwo.ExampleG2SL4Group
import PhaseTwo.GroundGrade
import CharTwo.ConeGrading

/-! # The square embedding into inverse-twisted cohomology -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.G2SL4
variable [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

def squareEmbedding : G.Cone →ₐ[K] Untwist K G.H where
  __ := (Untwist.of K G.H).toRingHom.comp (sqMapH G red)
  commutes' c := by
    rw [Untwist.algebraMap_eq]
    apply congrArg (Untwist.of K G.H)
    apply evalH_injective_of_reductive G red
    rw [evalH_sqMapH,AlgHom.commutes,map_pow]

omit [IsAlgClosed K] in
theorem square_injective : Function.Injective (squareEmbedding red) :=
  (Untwist.of K G.H).injective.comp (sqMapH_injective G red)

omit [IsAlgClosed K] in
theorem square_eval (f : G.Cone) : G.evalH (Untwist.val (squareEmbedding red f)) = f^2 :=
  evalH_sqMapH G red f

theorem square_act (g : G.Point K) (f : G.Cone) :
    (G.cupUntwist red.smooth).act g (squareEmbedding red f) =
      squareEmbedding red ((G.coneAction red.smooth).act g f) := by
  unfold cupUntwist
  rw [AlgebraAction.untwist_act]
  apply (Untwist.of K G.H).symm.injective
  apply evalH_injective_of_reductive G red
  change G.evalH (G.cupAction.act g (Untwist.val (squareEmbedding red f))) =
    G.evalH (Untwist.val (squareEmbedding red _))
  rw [← AlgebraAction.Equivariant.on_act (G.evalH_rational _),square_eval,square_eval,map_pow]

omit [IsAlgClosed K] in
theorem square_degree {q : ℕ} {f : G.Cone} (hf : f ∈ G.coneDegree q) :
    squareEmbedding red f ∈ Untwist.sub (G.Hq (q+q)) := by
  rw [Untwist.mem_sub,← G.evalH_graded_iff (evalH_injective_of_reductive G red),
    square_eval,pow_two]
  exact Ground.degree_mul hf hf

end
end PhaseTwo.Manuscript.Special
