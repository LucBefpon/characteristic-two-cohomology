import CharTwo.LocalTorusParts
import CharTwo.LocalCentralSolvable

/-!
# The neutral component of a torus centralizer

Given a uniform exponent into the torus, its connected centralizer
is solvable and is the product of the torus and its connected set
of unipotent points.
-/
namespace CharTwo.AffineGroup.Torus
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {r : ℕ}

theorem decompose (T : G.Torus r)
    (hpow : ∃ M : ℕ, 0 < M ∧ ∀ c ∈ Subgroup.centralizer (T.τ.range : Set (G.Point K)),
      c^M ∈ T.τ.range) :
    let X := neutral (Subgroup.centralizer (T.τ.range : Set (G.Point K)))
    G.SolvableConnected X ∧ G.Connected (unipotents X) ∧
      ∀ x ∈ X, ∃ t ∈ T.τ.range, ∃ u ∈ unipotents X, x = t*u := by
  let C := Subgroup.centralizer (T.τ.range : Set (G.Point K))
  let X := neutral C
  have hz : X ≤ C := neutral_le C
  have hc : G.Connected (X : Set (G.Point K)) := neutral_connected C
  have hle : T.τ.range ≤ C := by
    rintro _ ⟨t,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨s,rfl⟩
    rw [← map_mul,← map_mul,mul_comm]
  have ht : T.τ.range ≤ X := subset_neutral hle T.connected_points T.τ.range.one_mem
  obtain ⟨M,hM,hm⟩ := hpow
  obtain ⟨k,hk⟩ := T.two_power hc hz ⟨M,hM,fun x hx => hm x (hz hx)⟩
  refine ⟨⟨neutral_closed (Hull.centralizer_closed _),hc,?_⟩,T.parts_connected hz ht hk hc,?_⟩
  · obtain ⟨W,ρ,hW,_,hi⟩ := G.finite_faithful
    apply central_power_solvable (π := ρ.comp X.subtype) (k := k)
      (hi.comp Subtype.val_injective)
    intro x
    exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext
      (Subgroup.mem_centralizer_iff.mp (hz y.property) _ (hk _ x.property)).symm
  · intro x hx
    obtain ⟨t,ht',_,hu⟩ := T.parts hz ht hk x hx
    exact ⟨t,ht',_,hu,(mul_inv_cancel_left _ _).symm⟩

end
end CharTwo.AffineGroup.Torus
