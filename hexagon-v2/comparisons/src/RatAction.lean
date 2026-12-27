import RatSum
import CharTwo.BarNerveDerived

/-!
# The full rational action on the sum of derived invariants

We use the regular-function model of the release to characterize the
action by conjugation on cocycle representatives over every test algebra.
The action is unique even as a coaction, by the generic point.
-/

noncomputable section
namespace CharTwo.RatCoh.First
open AffineGroup
set_option autoImplicit false

variable {K A B R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  [CommRing R] [Algebra K R] (G : AffineGroup K A) {L : AffineGroup K B}
attribute [local instance] finite_first finite_dist

def regular : G.FirstRegularH ≃ₐ[K] Total G :=
  G.regularExt.trans (algebraComparison G).symm

theorem regular_ext (x : G.FirstRegularH) :
    algebraComparison G (regular G x) = G.regularExt x :=
  (algebraComparison G).apply_symm_apply _

theorem regular_degree (n : ℕ) (x : G.FirstRegularH) :
    regular G x ∈ LinearMap.range (summand G n) ↔ x ∈ G.firstDegree n := by
  rw [← algebraComparison_degree, regular_ext, G.regularExt_grade]

theorem regular_pull (φ : L.Hom G) (x : G.FirstRegularH) :
    pull G φ (regular G x) = regular L (φ.pullRegularH x) := by
  apply (algebraComparison L).injective
  rw [algebraComparison_pull, regular_ext, regular_ext, φ.regularExt_pull]

theorem action_exists :
    ∃ X : G.AlgebraAction (Total G), X.Equivariant G.regularAction (regular G).symm.toAlgHom :=
  AlgebraAction.exists_of_injective _ _ (regular G).symm.injective
    (fun _ _ => (regular G).symm.surjective _)

def action : G.AlgebraAction (Total G) := (action_exists G).choose

theorem regular_rational : RationalIso G.regularAction (action G) (regular G) :=
  rationalIso_of_equivariant (AlgebraAction.Equivariant.reverse
    (e := (regular G).symm) (action_exists G).choose_spec)

theorem action_regular (u : G.Dual) (x : G.FirstRegularH) :
    (action G).rep.action u (regular G x) = regular G (G.regularAction.rep.action u x) :=
  AlgebraAction.Equivariant.on_rep (regular_rational G).forward u x

/-- The operators on the right are given by the pointwise formula
`AffineGroup.nerveCycle_test`, on lists of arguments over any test ring. -/
def Conjugation (X : G.AlgebraAction (Total G)) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (g : G.Point S) (u : S →ₗ[K] K)
    (z : G.FirstCocycles),
    X.rep.action (Dual.ofLin G (u.comp g.eval.toLinearMap)) (regular G (G.firstClass z)) =
      regular G (G.firstClass (G.nerveCycle (Dual.ofLin G (u.comp g.eval.toLinearMap)) z))

theorem action_test : Conjugation G (action G) := by
  intro S _ _ g u z
  rw [action_regular, G.regularAction_class]

theorem action_unique (X : G.AlgebraAction (Total G)) (h : Conjugation G X) :
    X = action G := by
  have e : X.ρ = (action G).ρ := by
    apply AlgHom.ext
    intro x
    obtain ⟨v, rfl⟩ := (regular G).surjective x
    obtain ⟨z, rfl⟩ := G.firstClass_surjective v
    apply Bar.FiniteGroup.slice_ext_right
    intro u
    exact (h G.generic u z).trans (action_test G G.generic u z).symm
  generalize action G = Y at *
  cases X
  cases Y
  congr

theorem action_grade (u : G.Dual) (n : ℕ) (x : Total G)
    (h : x ∈ LinearMap.range (summand G n)) :
    (action G).rep.action u x ∈ LinearMap.range (summand G n) := by
  obtain ⟨v, rfl⟩ := (regular G).surjective x
  rw [action_regular, regular_degree]
  exact G.regularAction_grade u ((regular_degree G n v).mp h)

theorem action_field (g : G.Point K) (x : Total G) :
    (action G).act g x = pull G (conjugate g) x := by
  obtain ⟨v, rfl⟩ := (regular G).surjective x
  exact (AlgebraAction.Equivariant.on_act (regular_rational G).forward g v).trans
    ((congrArg (regular G) (DFunLike.congr_fun (G.regularAction_field g) v)).trans
      (regular_pull G (conjugate g) v).symm)

theorem algebraComparison_rational : RationalIso (action G) G.extAction (algebraComparison G) := by
  apply rationalIso_of_equivariant
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  obtain ⟨v, rfl⟩ := (regular G).surjective x
  change G.extAction.rep.action u (algebraComparison G (regular G v)) =
    algebraComparison G ((action G).rep.action u (regular G v))
  rw [action_regular, regular_ext, regular_ext, G.regularExt_action]

end CharTwo.RatCoh.First

#print axioms CharTwo.RatCoh.First.regular_degree
#print axioms CharTwo.RatCoh.First.action_test
#print axioms CharTwo.RatCoh.First.action_unique
#print axioms CharTwo.RatCoh.First.action_grade
#print axioms CharTwo.RatCoh.First.action_field
#print axioms CharTwo.RatCoh.First.algebraComparison_rational
