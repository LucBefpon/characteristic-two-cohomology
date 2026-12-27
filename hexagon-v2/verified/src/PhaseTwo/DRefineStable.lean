import PhaseTwo.DRefineUnique
import PhaseTwo.RepDStrict

/-! # The inherited action on any stable intermediate algebra -/

namespace PhaseTwo.DRefine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A}
variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {Y Z : G.AlgebraAction C} {i : B →ₐ[K] C}


/-- Membership is tested only on translates by ground-field points. -/
def Stable (Y : G.AlgebraAction C) (S : Subalgebra K C) : Prop :=
  ∀ g : G.Point K, ∀ c ∈ S, Y.act g c ∈ S

theorem stable_of_action {S : Subalgebra K C} {U : G.AlgebraAction S}
    (h : U.Equivariant Y S.val) : Stable Y S := by
  intro g c hc
  exact (show Y.act g c = (U.act g ⟨c,hc⟩).val from Equivariant.on_act h g ⟨c,hc⟩).symm ▸
    (U.act g ⟨c,hc⟩).property

theorem unique_stable_action (sep : G.separating) {S : Subalgebra K C}
    (hs : Stable Y S) : ∃! U : G.AlgebraAction S, U.Equivariant Y S.val := by
  have hw : Symbol.Weights.Stable Y.rep.onPoints S.toSubmodule := by
    intro g a ha
    rw [act_rep]
    exact hs g a ha
  have h : ∃ U : G.AlgebraAction S, U.Equivariant Y S.val := by
    apply exists_of_injective Y _ Subtype.val_injective
    intro u a
    exact ⟨⟨_,Representation.stable_of_points sep _ S.toSubmodule hw a.property u⟩,rfl⟩
  obtain ⟨U,hU⟩ := h
  refine ⟨U,hU,fun V hV => action_ext sep (fun g => AlgHom.ext (fun a => ?_))⟩
  exact Subtype.ext ((Equivariant.on_act hV g a).symm.trans (Equivariant.on_act hU g a))

def action (sep : G.separating) {S : Subalgebra K C} (hs : Stable Y S) : G.AlgebraAction S :=
  (unique_stable_action sep hs).choose

theorem action_spec (sep : G.separating) {S : Subalgebra K C} (hs : Stable Y S) :
    (action sep hs).Equivariant Y S.val := (unique_stable_action sep hs).choose_spec.1

/-- No action or filtration is supplied in the ambient hypotheses. The
subring quantified over here has just the pointwise stability condition. -/
def StableGood [Infinite K] (sep : G.separating) {F : G.Flag} (d : F.Data)
    (Y : G.AlgebraAction C) (i : B →ₐ[K] C) : Prop :=
  ∃ S : Subalgebra K C, i.range ≤ S ∧ ∃ hs : Stable Y S,
    ∃ J : d.GoodFiltration (action sep hs), StrictToEnd J ∧ J.Rational sep

theorem stable_good_iff [IsAlgClosed K] (sep : G.separating) {F : G.Flag} (d : F.Data) :
    StableGood sep d Y i ↔ GoodSubalgebra d Y i := by
  constructor
  · rintro ⟨S,hS,hs,J,_⟩
    exact ⟨S,hS,action sep hs,fun g a => (Equivariant.on_act (action_spec sep hs) g a).symm,⟨J⟩⟩
  rintro ⟨S,hS,U,hU,hJ⟩
  have he : U.Equivariant Y S.val := equivariant_ground sep (fun g a => (hU g a).symm)
  have hs := stable_of_action he
  refine ⟨S,hS,hs,(strict_good_iff sep).mp ?_⟩
  rwa [(unique_stable_action sep hs).unique (action_spec sep hs) he]

end
end PhaseTwo.DRefine
