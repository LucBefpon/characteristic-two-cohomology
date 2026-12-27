import PhaseTwo.OrbitFieldStabilizerCriteria
import PhaseTwo.PointFieldMinimal

/-! # Exact fields for actual paired representatives -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem unique_along {α β : Type} (e : α ≃ β) {P : β → Prop} {Q : α → Prop}
    (h : ∀ x, P (e x) ↔ Q x) : (∃! y, P y) ↔ ∃! x, Q x := by
  constructor
  · rintro ⟨y,hy,k⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,(h x).mp hy,fun z hz => e.injective (k _ ((h z).mpr hz))⟩
  rintro ⟨x,hx,k⟩
  refine ⟨e x,(h x).mpr hx,?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := e.surjective y
  exact congrArg e (k _ ((h z).mp hy))

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
open SquarePair PointField
variable (p : Null G) (q : Invol G)

theorem cone_partner :
    (∃! y, Pair red p y) ↔ forwardField red (atNull p) = ⊥ := by
  rw [forward_trivial]
  exact unique_along (G.involutionPoints (R := K)) fun x => by
    change Paired red (atNull p) (G.involutionPoints.symm (G.involutionPoints x)) ↔ _
    rw [Equiv.symm_apply_apply]

theorem group_partner :
    (∃! x, Pair red x q) ↔ backwardField red (involutionEval q.val q.property) = ⊥ := by
  rw [backward_trivial]
  exact unique_along (nullPoints G).symm fun x => by
    change Paired red (nullPoints G ((nullPoints G).symm x)) _ ↔ _
    rw [Equiv.apply_symm_apply]

variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem cone_partner_field :
    (∃! y, Pair (red.extendField L) (extendNull red L p) y) ↔
      Nonempty (forwardField red (atNull p) →ₐ[K] L) := by
  rw [forward_universal]
  exact unique_along (involEquiv red L) fun f =>
    pair_coordinates red ((Algebra.ofId K L).comp (atNull p)) f

theorem group_partner_field :
    (∃! x, Pair (red.extendField L) x (extendGroup L q)) ↔
      Nonempty (backwardField red (involutionEval q.val q.property) →ₐ[K] L) := by
  rw [backward_universal]
  have he : involEquiv red L ((Algebra.ofId K L).comp (involutionEval q.val q.property)) =
      extendGroup L q :=
    (involEquiv red L).eq_symm_apply.mp (AlgHom.ext fun a => (extendGroup_apply L q a).symm)
  exact unique_along (nullEquiv red L) fun f => by
    rw [← he,pair_coordinates]
    rfl

theorem cone_partner_separable [Algebra.IsSeparable K L] :
    (∃! y, Pair (red.extendField L) (extendNull red L p) y) ↔ ∃! y, Pair red p y := by
  rw [cone_partner_field,forward_universal,forward_separable,cone_partner,forward_trivial]

theorem group_partner_separable [Algebra.IsSeparable K L] :
    (∃! x, Pair (red.extendField L) x (extendGroup L q)) ↔ ∃! x, Pair red x q := by
  rw [group_partner_field,backward_universal,backward_separable,group_partner,backward_trivial]

end
end PhaseTwo.OrbitFieldStabilizer
