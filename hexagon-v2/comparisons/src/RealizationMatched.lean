import RealizationCartan
import RealizationLabels

/-! # Corollary 11.1 on any matched integral target

Both geometric conditions and all representation inputs to the release
corollary follow from the match and the two ambient group hypotheses.
The target's own self-dual dominant lattice and degree are identified.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms
open CharTwo CharTwo.AffineGroup CharTwo.Symbol Realization
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]

theorem matched_corollary11_1 (red : G.Reductive) (e : Match d E) (i : d.Λ) :
    e.wt i.val ∈ E.Λ ∧ E.degree (e.wt i.val) = d.degree i.val ∧
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module L M) (_ : Module.Finite L M)
      (V : H.Representation M) (v : M) (Q : M →ₗ[L] Module.Dual L M),
      Highest E V (e.wt i.val) v ∧ SimpleAction V.onPoints ∧ Form V Q ∧
      (Even (d.degree i.val) → ∀ x y, Q x y = Q y x) ∧
      (Odd (d.degree i.val) → ∀ x, Q x x = 0) ∧
      (∀ {N : Type} [AddCommGroup N] [Module L N] (W : H.Representation N) (w : N),
        Highest E W (e.wt i.val) w → SimpleAction W.onPoints →
          ∃! u : M ≃ₗ[L] N, V.Intertwines W u.toLinearMap ∧ u v = w) := by
  have g := e.targetGeometry red
  obtain ⟨M,hM,mM,fM,V,v,Q,hv,hs,hQ,he,ho⟩ :=
    exists_corollary11_1 red e g.toCartan i
  refine ⟨(e.lambda_iff red g _).mpr i.property,e.label_degree red g i,
    M,hM,mM,fM,V,v,Q,hv,hs,hQ,he,ho,?_⟩
  intro N _ _ W w hw ht
  exact uniqueIntertwiner g hv hs hw ht

#check @matched_corollary11_1
#print axioms matched_corollary11_1
end PhaseTwo.Manuscript.Forms
