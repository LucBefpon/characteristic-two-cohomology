import PhaseTwo.ManuscriptEarlySpecialTranslation

/-! # The reduced loci are equivariantly isomorphic -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

theorem translate_pull : Pullback (reductive K n) (translate K) := by
  intro x a
  rw [translate_at,exponential]

theorem translate_surjective : Function.Surjective (translate K (n := n)) := by
  intro c
  apply all_of_jet (translate K).range _ c
  intro v hv
  apply tangent_injective
  rw [map_zero]
  ext i j
  apply hv
  refine ⟨u K n i j - (1 : MatrixN n (loci K n)) i j,?_⟩
  change translate K _ = z K n i j
  rw [map_sub,translate_u,Matrix.one_apply,Matrix.one_apply]
  split <;> simp

def translateIso (n : ℕ) [NeZero n] : loci K n ≃ₐ[K] N K n :=
  AlgEquiv.ofBijective _ ⟨(translate_pull K).injective,translate_surjective K⟩

theorem translate_equivariant (g : (group K n).Point K) (a : loci K n) :
    (onN K n).act g (translateIso K n a) =
      translateIso K n (((group K n).involutionAction (reductive K n).smooth).act g a) :=
  (translate_pull K).equivariant g a

theorem matrix_exp (x : Null (group K n)) :
    (points K n K (expPoint (reductive K n) x).val).val = 1 + tangent K n x.val := by
  rw [← exponential,exponent_val]

end
end PhaseTwo.Manuscript.Special
