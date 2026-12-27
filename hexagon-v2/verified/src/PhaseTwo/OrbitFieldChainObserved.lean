import PhaseTwo.OrbitFieldChainCut
import CharTwo.VertexOrbitTranslate

/-! # Observability is preserved under change of orbit representative -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit


theorem pull_invariant (sep : G.separating) {H D : Subgroup (G.Point K)} (j : G.Hom G)
    (hj : ∀ h ∈ H, j.point h ∈ D) {a : A} (ha : a ∈ G.rightInvariants D) :
    j.pull a ∈ G.rightInvariants H := by
  intro g hg
  apply sep
  intro k
  change G.regular (G.regularR g (j.pull a)) k = (j.point k).eval a
  rw [G.regular_right]
  change (j.point (k*g)).eval a = _
  rw [map_mul]
  exact (G.regular_right a _ _).symm.trans (congrArg (j.point k).eval (ha _ (hj g hg)))

theorem cut_pull (sep : G.separating) {H D : Subgroup (G.Point K)} (j : G.Hom G)
    (hj : ∀ h ∈ H, j.point h ∈ D) :
    cut G (G.rightInvariants D) ≤
      (cut G (G.rightInvariants H)).comap j.pull.toRingHom := by
  apply cut_le.mpr
  intro a ha
  change j.pull (_ - _) ∈ cut G (G.rightInvariants H)
  rw [map_sub,AlgHom.commutes,← j.counit a]
  exact cut_mem (pull_invariant sep j hj ha)

theorem Observed.of_translate (sep : G.separating) {X : G.AlgebraAction B}
    {p : B →ₐ[K] K} {g : G.Point K}
    (h : Observed (X.stabilizer (p.comp (X.act g⁻¹)))) : Observed (X.stabilizer p) := by
  have hj (u : G.Point K) (hu : u ∈ X.stabilizer p) :
      (conjugate g⁻¹).point u ∈ X.stabilizer (p.comp (X.act g⁻¹)) := by
    rw [conjugate_point,←base_inv,inv_inv]
    exact stabilizer_translate (u := g) rfl hu
  intro a ha
  have ht : (conjugate g).pull a ∈ Hull.ideal (X.stabilizer (p.comp (X.act g⁻¹))) := by
    intro u hu
    change ((conjugate g).point u).eval a = 0
    rw [conjugate_point]
    exact ha _ (translate_conj X p g u hu)
  have e := cut_pull sep (conjugate g⁻¹) hj (h ht)
  change (conjugate g⁻¹).pull ((conjugate g).pull a) ∈ cut G (G.rightInvariants (X.stabilizer p)) at e
  rwa [← AlgHom.comp_apply,← conjugate_mul,inv_mul_cancel,conjugate_one,AlgHom.id_apply] at e

end
end PhaseTwo.OrbitFieldChain
