import PhaseTwo.HeightGradedGrade
import CharTwo.IncreasingMap

/-! # Filtered algebra maps and associated graded maps after scalar extension -/

namespace PhaseTwo.HeightGraded
noncomputable section
open CharTwo HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {U : Increasing K R} {V : Increasing L S} {e : R →+* S}

namespace Base
variable (b : Base U V e)

variable {R' S' : Type} [CommRing R'] [Algebra K R'] [CommRing S'] [Algebra L S']
    {U' : Increasing K R'} {V' : Increasing L S'} {e' : R' →+* S'}
    (b' : Base U' V' e') {f : R →ₐ[K] R'} {g : S →ₐ[L] S'}
    (he : ∀ x, g (e x) = e' (f x))

include b b' he
theorem filtered_iff : U.Preserves U' f ↔ V.Preserves V' g := by
  constructor
  · intro hf m y hy
    rw [← b'.layers]
    apply (mem_extendSpace _ _ _).mpr
    intro p
    rw [b.scalar.part_natural b'.scalar f g he]
    exact hf m _ (b.part_mem m p hy)
  intro hg m x hx
  rw [← b'.mem_iff,← he]
  exact hg m _ (b.mem m hx)

theorem rees_natural (hf : U.Preserves U' f) (hg : V.Preserves V' g) (z : U.rees) :
    hg.reesMap (b.reesMap z) = b'.reesMap (hf.reesMap z) := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  refine Finsupp.ext fun m => ?_
  rw [hg.coeff,b.coeff,b'.coeff,hf.coeff,he]

theorem theta_natural (hf : U.Preserves U' f) (hg : V.Preserves V' g) (z : U.Gr) :
    hg.grMap (b.theta z) = b'.theta (hf.grMap z) := by
  obtain ⟨a,rfl⟩ := U.proj_surjective z
  exact congrArg V'.proj (b.rees_natural b' he hf hg a)

omit he in
theorem theta_equiv {j : R ≃ₐ[K] R'} {k : S ≃ₐ[L] S'}
    (hj : U.Preserves U' j.toAlgHom) (hj' : U'.Preserves U j.symm.toAlgHom)
    (hk : V.Preserves V' k.toAlgHom) (hk' : V'.Preserves V k.symm.toAlgHom)
    (hz : ∀ x, k (e x) = e' (j x)) (z : U.Gr) :
    Increasing.grEquiv hk hk' (b.theta z) = b'.theta (Increasing.grEquiv hj hj' z) :=
  b.theta_natural b' hz hj hk z

end Base
end
end PhaseTwo.HeightGraded
