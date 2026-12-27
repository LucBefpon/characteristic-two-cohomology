import PhaseTwo.DLeviParameters

/-! # The signed roots intrinsic to a subgroup of maximal rank -/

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


def roots (a : J.Data) (e : J.P ≃ₗ[ℤ] F.P) : Set F.P :=
  {β | e.symm β ∈ a.signedRoots}

omit [Algebra.FiniteType K A] in
theorem roots_iff (redL : L.Reductive) (hc : ι.ClosedImmersion)
    (hm : Matches ι e) (a : J.Data) (β : F.P) :
    β ∈ roots a e ↔ β ≠ 0 ∧ ∃ v ∈ subgroupLie (ι.point (R := K)).range,
      v ≠ 0 ∧ F.T.Weight β v := by
  change e.symm β ∈ a.signedRoots ↔ _
  have h0 : e.symm β ≠ 0 ↔ β ≠ 0 :=
    not_congr ((map_eq_zero_iff e.symm e.symm.injective))
  constructor
  · intro h
    obtain ⟨u,hu⟩ := signed_line redL h
    let q := push_parameter hm u (e.apply_symm_apply β)
    refine ⟨h0.mp ((a.signed_roots redL _).mp h).1,q.vector,
      q.vector_in (fun t => ⟨u.u t,rfl⟩),?_,q.vector_weight⟩
    rw [show q.vector = _ from push_tangent hm u (e.apply_symm_apply β)]
    exact fun h => hu (ι.inj_tangent hc (h.trans (map_zero _).symm))
  rintro ⟨hβ,v,hv,hne,hw⟩
  obtain ⟨u,rfl⟩ := tangent_lift hc hv
  refine (a.signed_roots redL _).mpr ⟨h0.mpr hβ,u,?_,
    (tangent_weight_iff hc hm _ _).mpr ?_⟩
  · exact fun h => hne (h ▸ map_zero _)
  rwa [e.apply_symm_apply]

theorem roots_subset (red : G.Reductive) (redL : L.Reductive)
    (hc : ι.ClosedImmersion) (hm : Matches ι e) (d : F.Data) (a : J.Data) :
    roots a e ⊆ (d.signedRoots : Set F.P) := by
  intro β h
  obtain ⟨hβ,v,_,hv,hw⟩ := (roots_iff redL hc hm a β).mp h
  exact (d.signed_roots red _).mpr ⟨hβ,v,hv,hw⟩


end
end PhaseTwo.DLevi
