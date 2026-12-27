import PhaseTwo.Splitting
import CharTwo.SymbolBiOrderReesAction

/-!
# The equivariant constant family of Theorem 7.6

The action on the extended Rees ring is the existing Laurent coefficient
action. On the source we characterize the polynomial action by all linear
functionals on the coordinate ring, so that no density of field points is
needed. The parameter is unaffected and every coefficient transforms under
the original action on self-Ext.
-/
namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.ConstantRees
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

attribute [local instance] polyExtAlgebra

/-- The same polynomial-algebra equivalence, viewed over the ground field. -/
def constantFamily : Polynomial G.FirstExt ≃ₐ[K] G.tateRees :=
  AlgEquiv.ofRingEquiv (f := (constantRees red).toRingEquiv) fun c => by
    change (splitting_spec red).constantReesHom (Polynomial.C (algebraMap K G.FirstExt c)) = _
    rw [(splitting_spec red).constantReesHom_C]
    exact (splitting_spec red).toTateReesBase.commutes c

theorem constantFamily_homogeneous (n q : ℕ) {x : G.FirstExt} (hx : x ∈ G.FirstExtq q) :
    (constantFamily red (Polynomial.monomial n x)).val =
      AddMonoidAlgebra.single ((n : ℤ) - (q : ℤ)) (splitting red x) :=
  (splitting_spec red).constantReesHom_monomial_hom n q hx

theorem constantFamily_homogeneous_action (u : G.Dual) (n q : ℕ)
    {x : G.FirstExt} (hx : x ∈ G.FirstExtq q) :
    (G.tateReesAction red.smooth).rep.action u (constantFamily red (Polynomial.monomial n x)) =
      constantFamily red (Polynomial.monomial n (G.extAction.rep.action u x)) := by
  have hq := (G.conjugationActions red.smooth).ext_degree q x hx u
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [G.tateRees_coeff, constantFamily_homogeneous red n q hx,
    constantFamily_homogeneous red n q hq, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single]
  by_cases hi : i = (n : ℤ) - (q : ℤ)
  · rw [hi, Finsupp.single_eq_same, Finsupp.single_eq_same]
    exact AlgebraAction.Equivariant.on_rep (splitting_spec red).equivariant.forward u x
  rw [Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hi, map_zero]

theorem constantFamily_monomial_action (u : G.Dual) (n : ℕ) (x : G.FirstExt) :
    (G.tateReesAction red.smooth).rep.action u (constantFamily red (Polynomial.monomial n x)) =
      constantFamily red (Polynomial.monomial n (G.extAction.rep.action u x)) := by
  obtain ⟨S, hS⟩ := extInternal_decompose_nat x
  rw [← hS, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun q _ =>
    constantFamily_homogeneous_action red u n q (extInternal_proj_mem_FirstExtq q x)

/-- Coefficientwise rational action on the polynomial ring of self-Ext. -/
def PolynomialExtAction (X : G.AlgebraAction (Polynomial G.FirstExt)) : Prop :=
  ∀ (u : G.Dual) (p : Polynomial G.FirstExt) (n : ℕ),
    (X.rep.action u p).coeff n = G.extAction.rep.action u (p.coeff n)

/-- Theorem 7.6, equivariance of the constant isomorphism in both directions.
The action on the source is characterized independently by its coefficients. -/
theorem theorem7_6_equivariant :
    ∃ X : G.AlgebraAction (Polynomial G.FirstExt),
      PolynomialExtAction X ∧ RationalIso X (G.tateReesAction red.smooth) (constantFamily red) := by
  let e := constantFamily red
  obtain ⟨X, hX⟩ := AlgebraAction.exists_of_injective (G.tateReesAction red.smooth) e.toAlgHom
    e.injective (fun _ _ => e.surjective _)
  refine ⟨X, ?_, rationalIso_of_equivariant hX⟩
  intro u p i
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, map_add]
  | monomial n x =>
    have h : X.rep.action u (Polynomial.monomial n x) =
        Polynomial.monomial n (G.extAction.rep.action u x) := by
      apply e.injective
      exact (hX.on_rep u _).symm.trans (constantFamily_monomial_action red u n x)
    rw [h, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hi : i = n
    · rw [hi, Finsupp.single_eq_same, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hi, map_zero]

/-- Any action with the stated coefficient rule gives the same equivariance. -/
theorem constantFamily_rational {X : G.AlgebraAction (Polynomial G.FirstExt)}
    (hx : PolynomialExtAction X) :
    RationalIso X (G.tateReesAction red.smooth) (constantFamily red) := by
  obtain ⟨Y, hy, e⟩ := theorem7_6_equivariant red
  apply rationalIso_of_equivariant
  apply AlgebraAction.equivariant_action.mpr
  intro u p
  have h : Y.rep.action u p = X.rep.action u p :=
    AddMonoidAlgebra.ext (Finsupp.ext fun n => (hy u p n).trans (hx u p n).symm)
  rw [← h]
  exact AlgebraAction.Equivariant.on_rep e.forward u p

end
end PhaseTwo.Manuscript
