import PhaseTwo.ManuscriptPicardDepthDimension
import PhaseTwo.ManuscriptPicardTraceFibre

/-!
# The geometric complete intersection test in §10.3

Only field-valued support is required for a set of trace equations.
The complete intersection and the smoothness bound are local on the
fibre. The resulting Picard formula applies to arbitrary ground fields
of positive characteristic subject to the named geometric inputs.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L E A B C R T : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

namespace Depth

/-- A principal chart presented in affine n-space by a regular
sequence of length r, smooth outside a locus of dimension ≤ n−r−2.
The additive form also allows the empty exceptional locus. -/
def CompleteIntersection (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∃ (n r : ℕ) (q : Poly (Fin n) K →ₐ[K] A) (J : Ideal A),
    Function.Surjective q ∧ Sequence (RingHom.ker q) ⊥ r ∧
    ((r+2 : ℕ) : WithBot ℕ∞) + ringKrullDim (A ⧸ J) ≤ (n : WithBot ℕ∞) ∧
    ∀ t ∈ J, ¬ IsNilpotent t → Rep.InfSmooth K (Localization.Away t)

theorem CompleteIntersection.presentation [IsAlgClosed K] (h : CompleteIntersection K A) :
    Presentation K A := by
  obtain ⟨n,r,q,J,hq,hs,hc,hm⟩ := h
  refine ⟨_,_,inferInstance,q.toRingHom,r,J,hq,hs,?_,hm⟩
  apply codim_of_dimension
  let u := (Ideal.Quotient.mkₐ K J).comp q
  have hu : Function.Surjective u := (Ideal.Quotient.mkₐ_surjective K J).comp hq
  have hk : J.comap q.toRingHom = RingHom.ker u := by
    ext x
    change q x ∈ J ↔ Ideal.Quotient.mk J (q x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [hk,(Ideal.quotientKerAlgEquivOfSurjective hu).toRingEquiv.ringKrullDim,Fintype.card_fin]
  exact hc

def GoodFibre (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ P : Ideal A, P.IsMaximal → ∃ c ∉ P, CompleteIntersection K (Localization.Away c)

theorem GoodFibre.locallyPresented [IsAlgClosed K] (h : GoodFibre K A) : LocallyPresented K A := by
  intro P hP
  obtain ⟨c,hc,hq⟩ := h P hP
  exact ⟨c,hc,hq.presentation⟩

end Depth

/-- The geometric inputs from the character fibre. -/
def Steinberg (p : ℕ) (G : AffineGroup K A) : Prop :=
  ∃ I : Ideal A, Equations p G I ∧ Depth.GoodFibre K (A ⧸ I)

theorem Steinberg.cut [IsAlgClosed K] [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]
    [IsDomain (Coord p G)] (d : Steinberg p G) :
    TraceCut p G ∧ IsIntegrallyClosed (Coord p G) := by
  obtain ⟨I,hg,hd⟩ := d
  exact hg.normal hd.locallyPresented

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [FiniteDimensional K E] [IsGalois K E] [IsAlgClosed L]

theorem Cover.formula_of_steinberg (h : Cover π) (hs : SmoothConnected H) (d : SplitBorel p H E)
    (hg : Generated p H L) (hd : DenseClass p H L) (hf : Steinberg p (H.extendField L)) :
    h.Formula p := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := d.domain (L := L) hs
  let e := scalarEquiv (p := p) (G := H) (L := L)
  let := Function.Injective.isDomain e.symm e.symm.injective
  obtain ⟨he,hn⟩ := hf.cut
  exact h.formula hs d hg hd he hn

end PhaseTwo.ManuscriptPicard.Unipotent
