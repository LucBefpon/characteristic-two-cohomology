import PhaseTwo.DLeviUnique
import PhaseTwo.RepPosition
import PhaseTwo.CommExtension

/-! # Roots of a subgroup containing the given torus, without a choice of flags on it -/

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


/-- Nonzero weights of the subgroup with respect to the specified torus. -/
def weights (F : G.Flag) (H : Subgroup (G.Point K)) : Set F.P :=
  {β | β ≠ 0 ∧ ∃ v ∈ subgroupLie H, v ≠ 0 ∧ F.T.Weight β v}

omit [Algebra.FiniteType K A] in
theorem weights_eq (redL : L.Reductive) (hc : ι.ClosedImmersion)
    (hm : Matches ι e) (a : J.Data) :
    weights F (ι.point (R := K)).range = roots a e :=
  Set.ext fun β => (roots_iff redL hc hm a β).symm

theorem image_reductive (redL : L.Reductive) (hc : ι.ClosedImmersion) :
    (Hull.scheme (ι.point (R := K)).range).Reductive := by
  obtain ⟨u,v,_,_,hl,hr⟩ := hc.isomorphic_hull (L.separating_of_smooth redL.smooth)
  exact Commutator.reductive_iso ⟨u,v,hl,hr⟩ redL

theorem matched_hull (red : G.Reductive) (d : F.Data)
    (H : Subgroup (G.Point K)) (h : (Hull.scheme H).Reductive)
    (ht : F.T.τ.range ≤ H) :
    ∃ (Q : (Hull.scheme H).Flag) (_ : Q.Data) (u : Q.P ≃ₗ[ℤ] F.P),
      Matches (Hull.incl H) u := by
  let T := Hull.torus H F.T ht
  have hmax : T.Maximal := inherited_maximal red d ht
  obtain ⟨N,O,hN,hO,he,_⟩ := inherited_chamber h T hmax (inherited_regular red d ht)
  let Q : (Hull.scheme H).Flag := ⟨F.rank,T,hmax,N,O,hN,hO,he⟩
  obtain ⟨x⟩ := Q.data_exists h
  refine ⟨Q,x,LinearEquiv.refl ℤ F.P,fun t => ?_⟩
  have hu : CharTwo.Lattice.pullPoints K (LinearEquiv.refl ℤ F.P).symm.toLinearMap t = t :=
    funext fun i => CharTwo.Lattice.character_unit t i
  rw [hu]
  rfl


end
end PhaseTwo.DLevi
