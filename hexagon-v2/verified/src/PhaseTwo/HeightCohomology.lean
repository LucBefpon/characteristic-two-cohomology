import PhaseTwo.HeightEven
import PhaseTwo.FrobeniusActionActionsIso

/-! # The three intrinsic relative height filtrations on cohomology -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {X : G.AlgebraAction R} {Y : G.AlgebraAction S}

theorem preserves (red : G.Reductive) {f : R →ₐ[K] S}
    (hf : X.Equivariant Y f) :
    (half (height red X)).Preserves (half (height red Y)) f := by
  have hv : X.rep.Intertwines Y.rep f.toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr hf.on_rep
  exact fun _ _ hx => map_height red hv hx

variable (red : G.Reductive)

def H : Increasing K G.FirstExt := half (height red G.extAction)
def T : Increasing K G.T := half (height red G.tateAction)
def BarH : Increasing K G.H := half (height red G.cupAction)

theorem H_eq : H red = height (twist_red red) (derived red.smooth) :=
  (twist_height red (derived_factor red.smooth)).symm

theorem T_eq : T red = height (twist_red red) (tate red.smooth) :=
  (twist_height red (tate_factor red.smooth)).symm

theorem BarH_eq : BarH red = height (twist_red red) (bar red.smooth) :=
  (twist_height red (bar_factor red.smooth)).symm

def extActions : InducedActions (H red) G.extAction (derived red.smooth) :=
  heightActions red (derived_factor red.smooth)

def tateActions : InducedActions (T red) G.tateAction (tate red.smooth) :=
  heightActions red (tate_factor red.smooth)

def barActions : InducedActions (BarH red) G.cupAction (bar red.smooth) :=
  heightActions red (bar_factor red.smooth)

theorem bar_forward : (BarH red).Preserves (H red) G.barExt.toAlgHom :=
  preserves red G.bar_to_ext

theorem bar_backward : (H red).Preserves (BarH red) G.barExt.symm.toAlgHom :=
  preserves red G.ext_to_bar

theorem forward : (H red).Preserves (T red) (splitting red).toAlgHom :=
  preserves red (splitting_spec red).equivariant.forward

theorem backward : (T red).Preserves (H red) (splitting red).symm.toAlgHom :=
  preserves red (splitting_spec red).equivariant.backward

theorem splitting_iff (m : ℤ) (x : G.FirstExt) :
    splitting red x ∈ (T red).space m ↔ x ∈ (H red).space m := by
  refine ⟨fun hx => ?_,forward red m x⟩
  exact (splitting red).symm_apply_apply x ▸
    (show (splitting red).symm (splitting red x) ∈ (H red).space m from backward red m _ hx)

end
end PhaseTwo.CohomologyHeight
