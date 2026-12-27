import PhaseTwo.ManuscriptOppositionLift
import PhaseTwo.ManuscriptSteinbergSelfTriangular
import PhaseTwo.ManuscriptSteinbergUnipotent

/-!
# Solvability of the two contracted products

Part of the geometric input to Corollary 10.3 in arbitrary positive characteristic.
-/
namespace PhaseTwo.ManuscriptOpposition
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Torus
open CharTwo.Symbol PhaseTwo.ManuscriptPicard.Unipotent PhaseTwo.Manuscript.Forms
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} {π : Symbol.Action K (G.Point K) V}

variable [IsAlgClosed K] [Algebra.FiniteType K A] (p : ℕ) [Fact p.Prime] [CharP K p] (T : G.Torus r)
include p

theorem rising_solvable (η : Lattice r) : Group.IsSolvable (T.rising η) := by
  obtain ⟨W,π,hW,_,hi⟩ := G.finite_faithful
  let ρ := π.comp (T.rising η).subtype
  have inj : Function.Injective ρ := hi.comp Subtype.val_injective
  obtain ⟨k,hk⟩ := PhaseTwo.ManuscriptPicard.Unipotent.uniform p G
  have hu (g : T.rising η) : ρ g ^ (p^k : ℕ) = 1 := by
    rw [← map_pow,show g^(p^k : ℕ) = 1 from Subtype.ext
      (hk K g.val (CrossSection.Flags.rising_power p g.property)),map_one]
  obtain ⟨U,h⟩ := CrossSection.Centralizer.unipotent_chain hu
  refine ⟨Module.finrank K W,bot_unique ?_⟩
  intro g hg
  apply inj
  rw [map_one]
  apply LinearMap.ext
  intro v
  have he := h.derived _ hg 0 v (by rw [h.start];exact Submodule.mem_top)
  rw [zero_add,h.finish,Submodule.mem_bot,sub_eq_zero] at he
  exact he

theorem half_solvable (η : Lattice r) : G.SolvableConnected (T.half η) := by
  refine ⟨T.half_closed η,T.half_connected η,Group.isSolvable_commutator_iff.mp ?_⟩
  let P := T.half η
  let U := T.rising η
  have hle : commutator P ≤ U.comap P.subtype := by
    apply Subgroup.commutator_le.mpr
    intro g _ h _
    exact T.half_commutator g.property h.property
  let k : commutator P →* U := ((P.subtype).subgroupComap U).comp (Subgroup.inclusion hle)
  let : Group.IsSolvable U := rising_solvable p T η
  exact Group.isSolvable_of_isSolvable_injective (f := k)
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : U => z.val) h))

end
end PhaseTwo.ManuscriptOpposition
