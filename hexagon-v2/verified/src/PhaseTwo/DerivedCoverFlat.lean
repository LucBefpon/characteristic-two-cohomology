import PhaseTwo.DerivedCoverConnected

/-!
# Faithful flatness over the derived group
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Vertex.Family
variable {X : Type} [Group X]
namespace Realization
variable (D : Realization G I X)

open CharTwo.OrbitOpen
variable [CharP K 2] [IsAlgClosed K] [Finite I] [Algebra.FiniteType K A]

theorem faithful (red : G.Reductive) (hn : NoFiniteImage X) (hπ : Function.Surjective D.π) :
    FaithfullyFlat D.morph.pull.toRingHom := by
  let := D.finiteType
  let := D.domain hn
  have hi := D.injective red hπ
  have hc : Covers D.morph.pull (charts D.morph.pull) := by
    rw [← Residual.map_as_orbit]
    exact orbit_cover_domain _ _ (by rw [Residual.map_as_orbit]; exact hi)
  have h : Covers (AlgHom.id K A) (charts D.morph.pull) := by
    apply covers_of_points
    intro p
    obtain ⟨x,hx⟩ := D.point_surjective hπ ⟨p⟩
    have he : x.eval.comp D.morph.pull = p := congrArg Point.eval hx
    have h' := hc.comp x.eval
    rw [he] at h'
    by_contra! hz
    have hk : Ideal.span (p '' charts D.morph.pull) ≤ ⊥ := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨s,hg,rfl⟩
      exact hz s hg
    rw [show Ideal.span (p '' charts D.morph.pull) = ⊤ from h'] at hk
    exact top_ne_bot (le_bot_iff.mp hk)
  let := D.morph.pull.toAlgebra
  refine ⟨flat_of_cover hc,?_⟩
  intro M _ _
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact h.vanish x fun s ht => chart_pure ht.2 ((map_ne_zero_iff _ hi).mpr ht.1) x hx

end Realization
end
end PhaseTwo.DerivedCover

