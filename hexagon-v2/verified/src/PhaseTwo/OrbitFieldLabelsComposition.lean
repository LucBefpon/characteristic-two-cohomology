import PhaseTwo.OrbitFieldLabelsTower

/-! Uniqueness of a map between scalar extensions on the original algebra. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open OrbitField OrbitFieldSplit HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 860000
variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
variable {E D U : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [CommRing D] [Algebra E D] [CommRing U] [Algebra L U]
    {i : B →+* D} {k : D →+* U} (v : Scalar.Extends K E i) (w : Scalar.Extends E L k)

include v in
omit [Algebra K L] [IsScalarTower K E L] in
theorem ground_ext {p q : D →+* C} (hp : Scalar.Extends E L p) (hq : Scalar.Extends E L q)
    (e : ∀ b, p (i b) = q (i b)) : p = q := by
  apply RingHom.ext
  intro x
  obtain ⟨s,hs⟩ := v.expand x
  rw [← hs]
  simp only [map_sum,Algebra.smul_def,map_mul,hp.scalar,hq.scalar,e]

variable {M N P Q : Type} [Field M] [Algebra K M] [Algebra E M] [Algebra M L]
    [IsScalarTower K E M] [IsScalarTower K M L] [IsScalarTower E M L]
    [CommRing N] [Algebra M N] [CommRing P] [Algebra M P] [CommRing Q] [Algebra L Q]
    {r : B →+* N} {s : D →+* P} {t : N →+* Q}
    (f : Scalar.Extends K M r) (g : Scalar.Extends E M s) (z : Scalar.Extends M L t)

theorem transition_comp :
    (transition h f z).comp (transition f v g) = transition h v w := by
  apply ground_ext v (compose (transition_extends f v g) (transition_extends h f z))
    (transition_extends h v w)
  intro b
  rw [RingHom.comp_apply,transition_apply,transition_apply,transition_apply]

end
end PhaseTwo.OrbitFieldLabels
