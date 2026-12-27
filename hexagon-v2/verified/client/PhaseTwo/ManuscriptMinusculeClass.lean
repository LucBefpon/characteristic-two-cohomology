import PhaseTwo.ManuscriptMinusculeBorel

/-!
# The subset polynomial as a homogeneous Ext class
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b μ lam ν : F.P} {x y f : A}

variable (hp : Pinned p) (hm : IsMinuscule d lam) (hΓ : lam ∈ d.Γ)
include hp hm hΓ

theorem closed : G.polyD.d (sum hp lam) = 0 := by
  rw [← formula hp hm]
  exact initialForm_cycle_of_Γ hp.red F d _ hΓ (dominant hm)

def cycle (hp : Pinned p) (hm : IsMinuscule d lam) (hΓ : lam ∈ d.Γ) : G.polyD.cycles :=
  ⟨sum hp lam,closed hp hm hΓ⟩

def representative (hp : Pinned p) (hm : IsMinuscule d lam) (hΓ : lam ∈ d.Γ) :=
  G.barExt (G.cupClass (cycle hp hm hΓ))

theorem restriction : (Hull.incl F.minus).pullExt (representative hp hm hΓ) ≠ 0 := by
  apply survives_borel hp (z := cycle hp hm hΓ)
  change G.model.atVector _ (sum hp lam) = 1
  rw [← formula hp hm,initialForm_at_X]

theorem nonzero : representative hp hm hΓ ≠ 0 := fun h =>
  restriction hp hm hΓ (by rw [h,map_zero])

theorem degree : representative hp hm hΓ ∈ G.FirstExtq (d.degree lam).toNat := by
  rw [representative,G.barExt_mem_iff,← G.comparison_mem_iff,G.cupClass_compare]
  apply G.polyD.mem_piece.mpr
  refine ⟨cycle hp hm hΓ,?_,rfl⟩
  change (sum hp lam).IsHomogeneous (d.degree lam).toNat
  rw [← formula hp hm]
  exact initialForm_homogeneous _ _ _ _ _

theorem weight (t : TorusPoints K F.rank) :
    G.extAction.act (F.T.τ t) (representative hp hm hΓ) =
      (character ((2 : ℤ) • lam) t : K) • representative hp hm hΓ := by
  have h : G.cycleAction.rep.action (G.pointDual (F.T.τ t)) (cycle hp hm hΓ) =
      (character ((2 : ℤ) • lam) t : K) • cycle hp hm hΓ := by
    apply Subtype.ext
    rw [G.cycle_action_val]
    rw [show G.adjoint.rep.action (G.pointDual (F.T.τ t)) (cycle hp hm hΓ).val =
        G.adjoint.act (F.T.τ t) (cycle hp hm hΓ).val from (G.adjoint.act_apply _ _).symm]
    change G.adjoint.act (F.T.τ t) (sum hp lam) = (character ((2 : ℤ) • lam) t : K) • (sum hp lam)
    rw [← formula hp hm,initialForm_torus_weight,← (d.mem_Γ lam).mp hΓ,two_smul]
  rw [G.extAction.act_apply]
  change G.extAction.rep.action (G.pointDual (F.T.τ t)) (representative hp hm hΓ) = _
  rw [representative,G.ext_action,G.cup_action_cls,h,map_smul,map_smul]

end
end PhaseTwo.ManuscriptMinuscule
