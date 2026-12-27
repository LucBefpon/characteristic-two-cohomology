import PhaseTwo.ManuscriptEarlyLongPolynomial

/-! # A polynomial numerator with a squared denominator yields the required regular germ -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Stabilization
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {W J I : Type} [AddCommGroup W] [Module K W] [Fintype J] [Fintype I]
    {P : Law K W J} {y : G.lie} {hy : G.rsq y = 0}

open MvPolynomial Germ

theorem tangent_vector {B : Type} [CommRing B] [Algebra K B]
    (x : B →ₐ[K] K) (a : tangentSpace x) (g : G.Q →ₐ[K] B) (t : G.lie)
    (h : ∀ i, a.val (g (X i)) = G.lieBasis.coord i t) :
    a.val.comp (G.vector g) = t.val.lin := by
  apply LinearMap.ext
  intro b
  change a.val (g (G.linearJet b)) = t.val.lin b
  rw [G.linearJet_apply,← G.jetCovector_apply,← G.model.atVector_linear,Restricted.linear,
    map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul g,map_mul (G.model.atVector t),G.model.atVector_X,G.model.atVector_C,C_eq_algebraMap,
    g.commutes,a.property,tangent_scalar,mul_zero,zero_add,x.commutes,
    Algebra.algebraMap_self_apply,h,mul_comm]
  rfl

theorem Lift.slice [IsAlgClosed K] (s : Lift hy P) :
    Nonempty (Slice.Data hy P) := by
  obtain ⟨f,d,hd,hf,hc,hv⟩ := s.polynomial
  obtain ⟨g,h₀,hδ,ha⟩ := unscale (E := P.D) G.model.quadratic f d hd hc
  exact ⟨⟨g,h₀.trans hf,hδ,s.rep,fun a => tangent_vector _ _ _ _ fun i =>
    (ha a i).trans (hv a i),s.ker,s.disj,s.gen⟩⟩

end
end PhaseTwo.Manuscript.Long
