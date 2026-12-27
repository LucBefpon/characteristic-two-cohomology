import PhaseTwo.ManuscriptEmbeddingModelCancel
import CharTwo.SymbolFlag
import CharTwo.VertexCharacters
import Mathlib.FieldTheory.Perfect

/-!
# Normality needed to saturate the monoid of principal functions in characteristic zero

The Frobenius arguments for the source group do not apply to the target.
Instead, use separability over a polynomial normalization and translate
the nonzero conductor on the group to every closed point.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding.Model
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] [IsDomain B]

attribute [local instance] FractionRing.liftAlgebra

/-- Over a normal base in characteristic zero, the separable trace bound
applies to the whole fraction field of the finite algebra. -/
theorem finiteFromNormal {P : Type} [CommRing P] [IsDomain P] [CharZero P]
    [IsIntegrallyClosed P] [IsNoetherianRing P] (j : P →+* B)
    (hi : Function.Injective j) (hf : j.Finite) :
    Module.Finite B (integralClosure B (FractionRing B)) := by
  let := j.toAlgebra
  let : Module.IsTorsionFree P B := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  let : Module.Finite P B := hf
  let : Algebra.IsIntegral P B := Algebra.IsIntegral.of_finite P B
  let F := FractionRing P
  let T := FractionRing B
  let : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective P F)
  let : Module.Finite P (integralClosure P T) :=
    IsIntegralClosure.finite P F T (integralClosure P T)
  let := isNoetherian_of_isNoetherianRing_of_finite P (integralClosure P T)
  let u : integralClosure B T →ₐ[P] integralClosure P T :=
    ((integralClosure B T).val.restrictScalars P).codRestrict _
      (fun z => isIntegral_trans (R := P) z.val (show IsIntegral B z.val from z.property))
  have hu : Function.Injective u := fun _ _ eq => Subtype.ext (congrArg (fun t : integralClosure P T => (t : T)) eq)
  have : Module.Finite P (integralClosure B T) :=
    Module.Finite.of_injective u.toLinearMap hu
  exact Module.Finite.of_restrictScalars_finite P B _

variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B]

include L in
theorem normalizationFinite :
    Module.Finite B (integralClosure B (FractionRing B)) := by
  obtain ⟨_,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType L B)
  obtain ⟨σ,hσ,w,_,hi,hm⟩ := Vertex.Normalize.normalize (f ∘ MvPolynomial.X)
    (⊤ : Submodule L B) (fun _ => Submodule.mem_top) (by rwa [← MvPolynomial.aeval_unique f])
  let := Algebra.FiniteType.isNoetherianRing L (MvPolynomial σ L)
  exact finiteFromNormal (MvPolynomial.aeval (R := L) w).toRingHom hi hm

include L in
theorem conductorNonzero : conductor B ≠ ⊥ := by
  let T := FractionRing B
  let : Module.Finite B (integralClosure B T) := normalizationFinite (L := L)
  obtain ⟨c,hc,h⟩ := common (S := B) (E := T)
  refine (conductor B).ne_bot_iff.mpr ⟨c,fun a b hb eq => ?_,hc⟩
  let f := algebraMap B T
  have inj := IsFractionRing.injective B T
  have he := div_mul_cancel₀ (f a) ((map_ne_zero_iff f inj).mpr hb)
  obtain ⟨u,hu⟩ := h ⟨_,(equation_iff hb he).mp eq⟩
  change f c * (f a / f b) = f u at hu
  refine ⟨u,inj ?_⟩
  change f (c*a) = f (b*u)
  rw [map_mul,map_mul,← hu,mul_comm (f b),mul_assoc,he]

/-- No extra normality premise on the target group in Corollary 11.1. -/
theorem groupNormal (H : AffineGroup L B) : IsIntegrallyClosed B := by
  suffices h : (1 : B) ∈ conductor B by
    apply normal_of_power h 0
    intro a b z hz
    exact ⟨z,by simpa only [pow_zero,pow_one,one_mul] using hz⟩
  obtain ⟨c,hc,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (conductorNonzero (L := L) (B := B))
  by_contra h
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal (conductor B)
    (fun eq => h (by rw [eq]; exact Submodule.mem_top))
  obtain ⟨χ,hχ⟩ := Vertex.maximal_character L M
  let y : H.Point L := ⟨χ⟩
  apply hn
  apply H.separating_of_reduced
  intro z
  have hz : χ (H.rightRegular.act (y⁻¹ * z) c) = 0 :=
    RingHom.mem_ker.mp (by rw [hχ]; exact hle (translate_conductor H.rightRegular _ hc))
  change H.regular (H.rightRegular.act (y⁻¹ * z) c) y = 0 at hz
  rw [← AlgebraAction.act_rep,H.rightRegular_points,H.regular_right,mul_inv_cancel_left] at hz
  exact hz.trans (map_zero _).symm

#print axioms groupNormal

end PhaseTwo.Manuscript.Forms.Realization
