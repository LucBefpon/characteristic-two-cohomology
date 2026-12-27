import RealizationTorusPowers

/-! # Matrix-unipotent normal subgroups in characteristic zero

Use the actual matrix predicate of SymbolIndexReductive over arbitrary
algebraically closed extensions. No characteristic-two torsion test
enters this conclusion.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.Extension.FaceData Construction
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag}

theorem Construction.matrix_radical [IsAlgClosed L] [Algebra.FiniteType L B] (E : D.Data)
    (hm : ∀ J : Subgroup (H.Point L), Group.IsSolvable J → D.plus ≤ J → J = D.plus)
    (C : Type) [Field C] [Algebra L C] [IsAlgClosed C] (U : Subgroup (H.Point C))
    (hn : U.Normal) (hu : H.MatrixUnipotent U) : U = ⊥ := by
  obtain ⟨V,_,_,ρ,_,hi,hr,hρ⟩ := hu
  let π : Action C U V := ρ.comp U.subtype
  have h (u : U) : IsNilpotent (π u - 1) := hρ _ u.property
  obtain ⟨_,hc⟩ := Realization.unipotentFlag h
  have hs : Group.IsSolvable U := hc.solvable (hi.comp Subtype.val_injective)
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro u hU
  exact torus_unipotent ρ hi hr (geometric_normal_solvable E hm hn hs hU) (hρ u hU)

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem exists_reductive_match (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (red : G.Reductive) (d : F.Data) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra L B) (_ : Algebra.FiniteType L B) (_ : IsDomain B)
      (H : AffineGroup L B) (D : H.Flag) (E : D.Data) (_ : Match d E),
      Geometry E ∧ Algebra.FinitePresentation L B ∧ LiftsNilpotents L B ∧
      H.GeometricallyConnected ∧
      ∀ (C : Type) [Field C] [Algebra L C] [IsAlgClosed C] (U : Subgroup (H.Point C)),
        U.Normal → H.MatrixUnipotent U → U = ⊥ := by
  obtain ⟨hs,he⟩ := d.index_geometry red
  obtain ⟨_,hd,_,_⟩ := reductive_root_hypotheses d red
  obtain ⟨M,_,_,_,⟨S⟩⟩ := fullOperators L hs hd
  let := MatrixHull.finiteType S.group
  let := S.domain hs.positive
  let e := S.matching hs hd he
  have geo := e.targetGeometry red
  exact ⟨MatrixHull.Coord S.group,inferInstance,inferInstance,inferInstance,inferInstance,
    S.algebraic,S.flag hs hd,S.data hs hd he,e,geo,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance,
    S.algebraic.smooth_iff_lifts_nilpotents.mp geo.smooth,S.geometric hs.positive,
    matrix_radical (S.data hs hd he) (S.maximal_overgroup hs hd)⟩

#check @exists_reductive_match
#print axioms Construction.matrix_radical
#print axioms exists_reductive_match
end PhaseTwo.Manuscript.Forms
