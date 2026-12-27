import PhaseTwo.KernelFieldOrbit
import PhaseTwo.ABReviewScalar

/-! # Base change of the full scheme stabilizer, including any nilpotent structure -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000

open CharTwo.AffineGroup.AlgebraAction
variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hc : FieldTest.Compatible h X Y) {p : B →ₐ[K] K} {q : C →ₐ[L] L}
    (hp : ∀ b, q (j b) = algebraMap K L (p b))
variable {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]

include hc hp
theorem stabilizer_ideal :
    (X.schemeStabilizer p).ideal.map (Scalar.incl K L A) = (Y.schemeStabilizer q).ideal := by
  have htest {S : Type} [CommRing S] [Algebra L S] (g : (G.extendField L).Point S) :
      (Y.schemeStabilizer q).ideal ≤ RingHom.ker g.eval.toRingHom ↔
      (X.schemeStabilizer p).ideal.map (Scalar.incl K L A) ≤ RingHom.ker g.eval.toRingHom := by
    let := Algebra.compHom S (algebraMap K L)
    let := IsScalarTower.of_compHom K L S
    rw [← SubgroupEquations.test,stabilizer_point h hc hp,SubgroupEquations.test,
      Ideal.map_le_iff_le_comap]
    rfl
  let π (I : Ideal (L ⊗[K] A)) : (G.extendField L).Point ((L ⊗[K] A) ⧸ I) :=
    ⟨Ideal.Quotient.mkₐ L I⟩
  have hm (I : Ideal (L ⊗[K] A)) : RingHom.ker (π I).eval.toRingHom = I :=
    Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem
  apply le_antisymm
  · have ht := htest (π (Y.schemeStabilizer q).ideal)
    rw [hm] at ht
    exact ht.mp le_rfl
  have ht := htest (π ((X.schemeStabilizer p).ideal.map (Scalar.incl K L A)))
  rw [hm] at ht
  exact ht.mpr le_rfl

theorem stabilizer_range (S : Type) [CommRing S] [Algebra L S] :
    (((X.schemeStabilizer p).incl.scalarExtension L).point (R := S)).range =
      ((Y.schemeStabilizer q).incl.point (R := S)).range := by
  let := Algebra.compHom S (algebraMap K L)
  let := IsScalarTower.of_compHom K L S
  apply Subgroup.ext
  intro g
  rw [(Y.schemeStabilizer q).range,stabilizer_point h hc hp,← SubgroupEquations.range]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,((X.schemeStabilizer p).incl.scalarExtension_point L y).symm⟩
  rintro ⟨y,hy⟩
  refine ⟨((X.schemeStabilizer p).scheme.restrictPoint L S).symm y,
    (G.restrictPoint L S).injective ?_⟩
  rw [(X.schemeStabilizer p).incl.scalarExtension_point L,MulEquiv.apply_symm_apply,hy]

theorem stabilizer_iso :
    ∃ e : (Y.schemeStabilizer q).scheme.Isomorphism ((X.schemeStabilizer p).scheme.extendField L),
      ((X.schemeStabilizer p).incl.scalarExtension L).comp e.hom = (Y.schemeStabilizer q).incl := by
  obtain ⟨u,v,he,_,hl,hr⟩ := (Y.schemeStabilizer q).immersion.unique_of_range
    (ABReview.closed_scalar L (X.schemeStabilizer p).immersion)
    (fun S _ _ => (stabilizer_range h hc hp S).symm)
  exact ⟨⟨u,v,hl,hr⟩,he⟩

end
end PhaseTwo.KernelField
