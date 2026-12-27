import PhaseTwo.ManuscriptTransferVertex
import PhaseTwo.ManuscriptTransferConductor
import PhaseTwo.ManuscriptGorenstein

/-!
# Corollary 9.6, normality and Gorensteinness of the group closure

Normality of the Lie closure gives normality of the tangent ring.
The conductor then contains an element which is a unit at the identity.
This suffices because it is a stable ideal. Gorensteinness follows
from the result for the group normalization in Corollary 10.2.
-/
namespace PhaseTwo.ManuscriptTransfer
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}


open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Rep

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem onto (red : G.Reductive) (x : Null G) (hn : IsIntegrallyClosed (Coord x.property)) :
    Function.Surjective (group_inclusion red x) := by
  let := group_finite red x
  let := coord_domain red x
  let := Algebra.FiniteType.isNoetherianRing K (GroupCoord red x)
  let e := tangent_iso_of_normal red x hn
  let : IsDomain (Gr (adic (groupVertex red x))) := Function.Injective.isDomain e e.injective
  let : IsIntegrallyClosed (Gr (adic (groupVertex red x))) :=
    IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  have hi := group_normalization red x
  obtain ⟨u,hu,h⟩ := local_conductor (m := groupVertex red x) hi
  have h1 := vertex red x _ (conductor_stable hi.equivariant) u hu h
  intro v
  have he := h1 v
  rw [map_one,one_mul] at he
  exact he

theorem corollary9_6 (red : G.Reductive) (x : Null G) :
    (∀ (p : Ideal (Coord x.property)) [p.IsPrime],
      IsIntegrallyClosed (Localization.AtPrime p) →
      IsReduced (Localization.AtPrime (p.comap (tangentMap red x).toRingHom))) ∧
    (letI := coord_domain red x
     IsReduced (Localization.AtPrime
      ((⊥ : Ideal (Coord x.property)).comap (tangentMap red x).toRingHom))) ∧
    (IsIntegrallyClosed (Coord x.property) →
      IsIntegrallyClosed (GroupCoord red x) ∧ Gorenstein (GroupCoord red x)) := by
  refine ⟨fun p _ => tangent_reduced_normal red x p,tangent_generic_reduced red x,?_⟩
  intro hn
  let h := group_normalization red x
  let := h.target
  let := h.normal
  let e := AlgEquiv.ofBijective (group_inclusion red x) ⟨h.injective,onto red x hn⟩
  exact ⟨IsIntegrallyClosed.of_equiv e.symm.toRingEquiv,
    Vertex.gorenstein_equiv e.toRingEquiv (ManuscriptGorenstein.normalizations red x)⟩

end
end PhaseTwo.ManuscriptTransfer
