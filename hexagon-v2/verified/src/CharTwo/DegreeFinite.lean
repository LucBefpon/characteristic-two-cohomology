import CharTwo.DegreeMaps
import CharTwo.LocalUniversal
import CharTwo.IntegralPower

/-!
# Finite universal homeomorphisms on the orbit closures

All three inclusions in the chain are finite and contain all squares
of their targets. These conclusions hold on the affine closures.
No assertion of flatness on the boundary is needed.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open Degree
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}

namespace OrbitRow
variable (h : Y.OrbitRow y f F D)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)

theorem lower_squares : Local.Squares (h.lower s) :=
  fun a => ⟨middle f a,h.lower_middle s a⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
include h in
theorem middle_squares : Local.Squares (middle f).toRingHom := h.contains_squares

include s in
theorem upper_squares : Local.Squares h.upper.toRingHom := by
  intro z
  obtain ⟨a,rfl⟩ := (h.roots s).surjective z
  exact ⟨middle f a,h.upper_middle s a⟩

variable [Algebra.FiniteType K B]

theorem finite_composite : ((middle f).toRingHom.comp (h.lower s)).Finite := by
  let := h.domain
  let : CharP B 2 := charP_of_injective_ringHom (algebraMap K B).injective 2
  have eq : (middle f).toRingHom.comp (h.lower s) = iterateFrobenius B 2 1 :=
    RingHom.ext (h.middle_lower s)
  rw [eq]
  exact Normalization.finite_power K 1

theorem finite_lower : (h.lower s).Finite := by
  let := Algebra.FiniteType.isNoetherianRing K B
  exact Normalization.finite_of_injection (h.finite_composite s) h.middle_injective

include h s in
theorem finite_middle : (middle f).toRingHom.Finite := (h.finite_composite s).of_comp_finite

include s in
theorem finite_upper : h.upper.toRingHom.Finite := by
  have eq : h.upper.toRingHom = (h.roots s).toRingHom.comp (h.lower s) :=
    RingHom.ext fun x => ((h.roots s).apply_symm_apply (h.upper x)).symm
  rw [eq]
  exact (RingHom.Finite.of_surjective (h.roots s).toRingHom (h.roots s).surjective).comp
    (h.finite_lower s)

include h s in
theorem right_finiteType : Algebra.FiniteType K (Y.reducedRight y) := by
  rw [← RingHom.finiteType_algebraMap,← h.upper.comp_algebraMap]
  exact (h.finite_upper s).finiteType.comp (RingHom.finiteType_algebraMap.mpr inferInstance)

omit [Algebra.FiniteType K B] in
theorem universal :
    Local.UniversalHomeomorphism (h.lower s) ∧
    Local.UniversalHomeomorphism (middle f).toRingHom ∧
    Local.UniversalHomeomorphism h.upper.toRingHom := by
  let := h.domain
  let := Function.Injective.isDomain (middle f) h.middle_injective
  let : CharP B 2 := charP_of_injective_ringHom (algebraMap K B).injective 2
  let : CharP C 2 := charP_of_injective_ringHom (algebraMap K C).injective 2
  refine ⟨(h.lower_squares s).universal (CharTwo.add_self_eq_zero _) ?_,
    h.middle_squares.universal (CharTwo.add_self_eq_zero _) ?_,
    (h.upper_squares s).universal (CharTwo.add_self_eq_zero _) ?_⟩
  · rw [(RingHom.injective_iff_ker_eq_bot _).mp (h.lower_injective s)]
    exact bot_le
  · rw [(RingHom.injective_iff_ker_eq_bot (middle f).toRingHom).mp h.middle_injective]
    exact bot_le
  · rw [(RingHom.injective_iff_ker_eq_bot h.upper.toRingHom).mp h.upper_injective]
    exact bot_le

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction

#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.universal
#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.right_finiteType
