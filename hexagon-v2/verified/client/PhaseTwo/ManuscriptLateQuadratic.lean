import PhaseTwo.ManuscriptLateQuadraticInitial
import CharTwo.LocalToralSquare
import CharTwo.LocalTangent

/-! # Theorem 12.6, the toral polarization test

The degree-two part of the original square ideal has zero polarization
on any toral subspace. Thus a quadratic vanishing on the nullcone whose
toral polarization is nonzero detects nonreducedness. Under normality
of the reduced Lie cone, the same test works on the group scheme.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r : ℕ}

theorem toral_add (T : G.Torus r) {x y : G.lie} (hx : x ∈ subgroupLie T.τ.range)
    (hy : y ∈ subgroupLie T.τ.range) : G.rsq (x+y) = G.rsq x + G.rsq y := by
  apply sub_eq_zero.mp
  apply T.dChar_detect (Submodule.sub_mem _ (T.tangent_sq (Submodule.add_mem _ hx hy))
    (Submodule.add_mem _ (T.tangent_sq hx) (T.tangent_sq hy)))
  intro a
  rw [map_sub,map_add,T.dChar_sq (Submodule.add_mem _ hx hy),T.dChar_sq hx,T.dChar_sq hy,
    map_add,CharTwo.add_sq,sub_self]

omit [CharP K 2] in
private theorem high_product {ι : Type} (t : MvPolynomial ι K) {q : MvPolynomial ι K}
    {n : ℕ} (hn : 2 < n) (hq : q.IsHomogeneous n) :
    homogeneousComponent 2 (t * q) = 0 := by
  induction t using MvPolynomial.induction_on generalizing n q with
  | C c =>
    rw [homogeneousComponent_of_mem ((isHomogeneous_C ι c).mul hq),ite_eq_right (by omega)]
  | add a b ha hb => rw [add_mul,map_add,ha hn hq,hb hn hq,zero_add]
  | mul_X a i ha =>
    rw [mul_assoc]
    exact ha (n := 1+n) (by omega) ((isHomogeneous_X K i).mul hq)

variable [Algebra.FiniteType K A]

private def polar (x y : G.lie) : G.Q →ₗ[K] K :=
  (G.model.atVector (x+y)).toLinearMap -
    ((G.model.atVector x).toLinearMap + (G.model.atVector y).toLinearMap)

private theorem generator (x y : G.lie) (h : G.rsq (x+y) = G.rsq x + G.rsq y)
    (i : G.Index) (t : G.Q) :
    polar x y (homogeneousComponent 2 (t * G.polyD.d (X i))) = 0 := by
  have hi : (G.polyD.d (X i)).IsHomogeneous 2 := G.model.quadratic i
  induction t using MvPolynomial.induction_on with
  | C c =>
    rw [homogeneousComponent_of_mem ((isHomogeneous_C G.Index c).mul hi),ite_eq_left rfl]
    change G.model.atVector (x+y) (C c * G.model.D.d (X i)) -
      (G.model.atVector x (C c * G.model.D.d (X i)) +
        G.model.atVector y (C c * G.model.D.d (X i))) = 0
    simp only [map_mul,Restricted.atVector_C,Restricted.atVector_d_X,G.model_rsq,h,
      map_add,Finsupp.add_apply,mul_add,sub_self]
  | add a b ha hb => rw [add_mul,map_add,map_add,ha,hb,zero_add]
  | mul_X a j _ =>
    rw [mul_assoc,high_product a (n := 3) (by decide) ((isHomogeneous_X K j).mul hi),map_zero]

private def polarIdeal (x y : G.lie) : Ideal G.Q where
  carrier := {p | ∀ t : G.Q, polar x y (homogeneousComponent 2 (t*p)) = 0}
  zero_mem' t := by rw [mul_zero,map_zero,map_zero]
  add_mem' := by
    intro p q hp hq t
    rw [mul_add,map_add,map_add,hp t,hq t,zero_add]
  smul_mem' := by
    intro p q hq t
    rw [smul_eq_mul,← mul_assoc]
    exact hq _

theorem quadratic_polarization (T : G.Torus r) {x y : G.lie} (hx : x ∈ subgroupLie T.τ.range)
    (hy : y ∈ subgroupLie T.τ.range) {q : G.Q} (hq : q.IsHomogeneous 2)
    (h : q ∈ G.polyD.equations) :
    G.model.atVector (x+y) q = G.model.atVector x q + G.model.atVector y q := by
  have hs : G.polyD.equations ≤ polarIdeal x y := by
    rw [Differential.equations_variables]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact generator x y (toral_add T hx hy) i
  have hv : polar x y (homogeneousComponent 2 (1*q)) = 0 := hs h 1
  rw [one_mul,homogeneousComponent_of_mem hq,ite_eq_left rfl] at hv
  exact sub_eq_zero.mp hv

theorem quadratic_obstruction [IsAlgClosed K] (red : G.Reductive)
    (T : G.Torus r) {x y : G.lie} (hx : x ∈ subgroupLie T.τ.range)
    (hy : y ∈ subgroupLie T.τ.range) {q : G.Q} (hq : q.IsHomogeneous 2)
    (hv : ∀ v : G.lie, G.rsq v = 0 → G.model.atVector v q = 0)
    (hp : G.model.atVector (x+y) q ≠ G.model.atVector x q + G.model.atVector y q) :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧
      (IsIntegrallyClosed G.Cone → ¬ IsReduced (A ⧸ Inversion.equations G.σ)) := by
  have hr : q ∈ G.polyD.equations.radical := by
    apply G.polyD.restrict_eq_zero.mp
    apply CharTwo.PhaseTwo.AC.cone_ext (G := G)
    intro z
    rw [coneEval_poly,map_zero]
    exact hv z.val z.property
  have ho : q ∉ G.polyD.equations := fun h => hp (quadratic_polarization T hx hy hq h)
  refine ⟨fun h => ho ?_,fun hn => nonreduced_group_of_quad red hn hq hr ho⟩
  obtain ⟨n,hn⟩ := hr
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact IsNilpotent.eq_zero ⟨n,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

end
end PhaseTwo.ManuscriptLate
