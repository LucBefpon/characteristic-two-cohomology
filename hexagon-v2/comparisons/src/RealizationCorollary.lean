import RealizationReductive
import RealizationClassification
import RealizationComplexField

/-! # Corollary 11.1 on one actual complex realization of each source

The target, its based match and the representation are all outputs.
The same complex group works simultaneously for every label. The
statement also compares arbitrary simple rational modules on this
group with the dominant weights of the original lattice.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms
open CharTwo CharTwo.AffineGroup CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Match.classify {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
    {D : H.Flag} {E : D.Data} [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
    (e : Match d E) (red : G.Reductive)
    {M : Type} [AddCommGroup M] [Module L M] [Nontrivial M] (V : H.Representation M)
    (hs : SimpleAction V.onPoints) :
    ∃! a : F.P, d.Dominant a ∧ ∃ v, Highest E V (e.wt a) v := by
  obtain ⟨b,⟨hb,v,hv⟩,hu⟩ := (e.targetGeometry red).classification hs
  refine ⟨e.wt.symm b,⟨(e.dominant_iff _).mp ?_,v,?_⟩,?_⟩
  · rwa [LinearEquiv.apply_symm_apply]
  · rwa [LinearEquiv.apply_symm_apply]
  rintro a ⟨ha,w,hw⟩
  exact e.wt.injective ((hu _ ⟨(e.dominant_iff _).mpr ha,w,hw⟩).trans
    (e.wt.apply_symm_apply b).symm)

attribute [local instance] Realization.complexField

theorem complex_corollary11_1 (red : G.Reductive) (d : F.Data) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.FiniteType ℂ B) (_ : IsDomain B)
      (H : AffineGroup ℂ B) (D : H.Flag) (E : D.Data) (e : Match d E),
      Geometry E ∧ Algebra.FinitePresentation ℂ B ∧ LiftsNilpotents ℂ B ∧
      H.GeometricallyConnected ∧
      (∀ (C : Type) [Field C] [Algebra ℂ C] [IsAlgClosed C] (U : Subgroup (H.Point C)),
        U.Normal → H.MatrixUnipotent U → U = ⊥) ∧
      (∀ a : F.P, d.Dominant a →
        ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : Module.Finite ℂ M)
          (V : H.Representation M) (v : M), Highest E V (e.wt a) v ∧ SimpleAction V.onPoints) ∧
      (∀ {N : Type} [AddCommGroup N] [Module ℂ N] [Nontrivial N] (W : H.Representation N),
        SimpleAction W.onPoints → ∃! a : F.P, d.Dominant a ∧ ∃ w, Highest E W (e.wt a) w) ∧
      ∀ i : d.Λ, e.wt i.val ∈ E.Λ ∧ E.degree (e.wt i.val) = d.degree i.val ∧
        ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : Module.Finite ℂ M)
          (V : H.Representation M) (v : M) (Q : M →ₗ[ℂ] Module.Dual ℂ M),
          Highest E V (e.wt i.val) v ∧ SimpleAction V.onPoints ∧ Form V Q ∧
          (Even (d.degree i.val) → ∀ x y, Q x y = Q y x) ∧
          (Odd (d.degree i.val) → ∀ x, Q x x = 0) ∧
          (∀ {N : Type} [AddCommGroup N] [Module ℂ N] (W : H.Representation N) (w : N),
            Highest E W (e.wt i.val) w → SimpleAction W.onPoints →
              ∃! u : M ≃ₗ[ℂ] N, V.Intertwines W u.toLinearMap ∧ u v = w) := by
  obtain ⟨B,_,_,_,_,H,D,E,e,g,p,s,c,r⟩ := exists_reductive_match ℂ red d
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,H,D,E,e,g,p,s,c,r,?_,?_,?_⟩
  · exact fun a ha => g.irreducible ((e.dominant_iff a).mpr ha)
  · intro N _ _ _ W h
    exact e.classify red W h
  exact matched_corollary11_1 red e

#check @complex_corollary11_1
#print axioms Match.classify
#print axioms complex_corollary11_1
end PhaseTwo.Manuscript.Forms
