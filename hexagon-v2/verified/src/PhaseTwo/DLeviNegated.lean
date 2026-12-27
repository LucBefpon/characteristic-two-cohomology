import PhaseTwo.DLeviSubgroup

/-! # An intrinsic test for the subgroup specified by the open-cell involution -/

namespace PhaseTwo.DLevi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi
open LeviCheck.Position
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {L : AffineGroup K B}
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {M : AffineGroup K C}
    {F : G.Flag} {J : L.Flag} {P : M.Flag} {d : F.Data} {a : J.Data} {b : P.Data}
    {ι : L.Hom G} {μ : M.Hom G} {e : J.P ≃ₗ[ℤ] F.P} {f : P.P ≃ₗ[ℤ] F.P}
open _root_.PhaseTwo.Rep
variable {w : F.P ≃ₗ[ℤ] F.P}


/-- The only root data are on the ambient group. Membership of a weight is
tested on the tangent map of the supplied closed immersion. -/
def NegatedRoots (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) (ι : L.Hom G) : Prop :=
  ι.ClosedImmersion ∧ F.T.τ.range ≤ (ι.point (R := K)).range ∧
    ∀ β : F.P, (β ≠ 0 ∧ ∃ u : L.lie, u ≠ 0 ∧ F.T.Weight β (ι.tangent u)) ↔
      β ∈ d.signedRoots ∧ w β = -β

omit [Algebra.FiniteType K A] in
theorem weight_tangent (redL : L.Reductive) (hc : ι.ClosedImmersion) (β : F.P) :
    β ∈ weights F (ι.point (R := K)).range ↔
      β ≠ 0 ∧ ∃ u : L.lie, u ≠ 0 ∧ F.T.Weight β (ι.tangent u) := by
  constructor
  · rintro ⟨hne,v,hv,hz,hw⟩
    obtain ⟨u,rfl⟩ := tangent_lift hc hv
    exact ⟨hne,u,fun h => hz (h ▸ map_zero _),hw⟩
  rintro ⟨hne,u,hu,hw⟩
  refine ⟨hne,ι.tangent u,?_,fun h => hu (ι.inj_tangent hc (h.trans (map_zero _).symm)),hw⟩
  intro x hx
  have he : ι.pull x = 0 := L.separating_of_smooth redL.smooth fun g => by
    rw [← Hom.point_eval,hx _ ⟨g,rfl⟩,map_zero]
  rw [Hom.tangent_apply,he,map_zero]

omit [Algebra.FiniteType K A] in
theorem of_signed (redL : L.Reductive) (hc : ι.ClosedImmersion)
    (hm : Matches ι e) (a : J.Data)
    (h : ∀ α, α ∈ a.signedRoots ↔ e α ∈ d.signedRoots ∧ w (e α) = -e α) :
    NegatedRoots d w ι := by
  refine ⟨hc,?_,fun β => ?_⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨s,rfl⟩ := Matches.onto e t
    exact ⟨J.T.τ s,hm s⟩
  rw [← weight_tangent redL hc β,weights_eq redL hc hm a]
  change e.symm β ∈ a.signedRoots ↔ _
  rw [h,e.apply_symm_apply]

omit [Algebra.FiniteType K A] in
theorem of_position (redL : L.Reductive) (hc : ι.ClosedImmersion)
    (h : RootPosition d ι a e w) : NegatedRoots d w ι :=
  of_signed redL hc h.matches a h.signed


end
end PhaseTwo.DLevi
