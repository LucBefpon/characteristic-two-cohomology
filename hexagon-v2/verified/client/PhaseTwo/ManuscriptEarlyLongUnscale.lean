import PhaseTwo.ManuscriptEarlyLocalModelAt

/-! # Restoring a common invariant denominator in the lifted germ -/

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

variable {L : Type} {D : Differential K (Q L K)} {E : Differential K (Q J K)}
omit [Fintype J] in
theorem unscale (hq : Vertex.Quadratic D) (f : Q L K →ₐ[K] Q J K) (d : Q J K)
    (hd : O K J d = 1) (hc : ∀ i, f (D.d (X i)) = d^2 * E.d (f (X i))) :
    ∃ g : Q L K →ₐ[K] RingAt (O K J),
      (Germ.eval _).comp g = (O K J).comp f ∧
      (∀ b, g (D.d b) = (Germ.differential (O K J) E).d (g b)) ∧
      ∀ (a : tangentSpace (O K J)) i,
        (Germ.tangent (O K J) a).val (g (X i)) = a.val (f (X i)) := by
  let p := O K J
  obtain ⟨r,hr⟩ := (η_unit p (show p d ≠ 0 by rw [show p d = 1 from hd]; exact one_ne_zero)).exists_right_inv
  have he : Germ.eval p r = 1 := by
    have h := congrArg (Germ.eval p) hr
    rw [map_mul,eval_η,map_one,show p d = 1 from hd,one_mul] at h
    exact h
  let g : Q L K →ₐ[K] RingAt p := aeval fun i => r^2 * η p (f (X i))
  have hg (i) : g (X i) = r^2 * η p (f (X i)) := aeval_X _ _
  let δ := Germ.differential p E
  refine ⟨g,?_,?_,?_⟩
  · apply MvPolynomial.algHom_ext
    intro i
    change Germ.eval p (g (X i)) = p (f (X i))
    rw [hg,map_mul,map_pow,he,one_pow,one_mul,eval_η]
  · have hx (i) : g (D.d (X i)) = 1 * δ.d (g (X i)) := by
      rw [hom_scale (hq i) g ((η p).comp f) (r^2) hg,AlgHom.comp_apply,hc,map_mul,map_pow,
        hg,one_mul,δ.sq_mul,differential_base]
      rw [← mul_assoc,← pow_mul]
      have h : r ^ (2 * 2) * η p d ^ 2 = r ^ 2 := by
        calc
          _ = r^2 * (η p d * r)^2 := by ring
          _ = _ := by rw [hr,one_pow,mul_one]
      rw [h]
    intro b
    exact (chain_ext g 1 hx b).trans (one_mul _)
  intro a i
  rw [hg,(Germ.tangent p a).property,map_pow,he,one_pow,one_mul,tangent_base,
    sq,(Germ.tangent p a).property,twice K,mul_zero,add_zero]

end
end PhaseTwo.Manuscript.Long
