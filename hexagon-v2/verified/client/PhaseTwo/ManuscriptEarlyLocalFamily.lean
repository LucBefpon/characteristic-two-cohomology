import PhaseTwo.ManuscriptEarlyLocalVelocity

/-! # Multiplying the one-parameter directions at the identity -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Path
open CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
variable {G : AffineGroup K A} {q : B →ₐ[K] K}
  (hq : ∀ x, q x ≠ 0 → IsUnit x)

variable [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K]

include hq in
theorem family (red : G.Reductive) {ι : Type} (x : ι → G.lie)
    (w : ι → B) (hw : ∀ i, q (w i) = 0) (s : Finset ι) :
    ∃ g : G.Point B, q.toLinearMap.comp g.eval.toLinearMap = (1 : G.Point K).eval.toLinearMap ∧
      ∀ v : tangentSpace q,
        v.val.comp g.eval.toLinearMap = (∑ i ∈ s, v.val (w i) • x i).val.lin := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,?_,fun v => ?_⟩
    · ext a
      simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Point.one_eval,AlgHom.commutes]
    · rw [Finset.sum_empty]
      change _ = (0 : G.Dual).lin
      ext a
      rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Point.one_eval,
        Algebra.algebraMap_eq_smul_one,map_smul,Germ.tangent_one,smul_zero,Dual.lin_zero,
        LinearMap.zero_apply]
  | @insert i s hi ih =>
    obtain ⟨g,hg,vg⟩ := direction hq red (x i) (hw i)
    obtain ⟨p,hp,vp⟩ := ih
    refine ⟨g*p,?_,fun v => ?_⟩
    · rw [Point.mul_lin,G.conv_extend,hg,hp,G.conv_one]
    · rw [Point.mul_lin,Gauge.conv_deriv G q v.val v.property,hg,hp,G.conv_one,G.one_conv,
        vg,vp,Finset.sum_insert hi]
      rfl

end Path

end
end PhaseTwo.Manuscript.Local
