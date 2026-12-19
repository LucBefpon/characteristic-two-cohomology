import CharTwo.VertexHeightPairing
import CharTwo.VertexSymmetry

/-!
# The Gorenstein consequence for a singly filtered ring

The filtered ring need have no internal grading. A symmetric polynomial
basis on its associated graded algebra in the height grading suffices.
The center of symmetry may be strictly below the critical degree for
the two-column argument.
-/

noncomputable section
namespace CharTwo.Vertex

open Free Regular MvPolynomial
set_option autoImplicit false

variable {σ B K C R : Type} [Field K] [CommRing C] [CommRing R] [Algebra K C] [Algebra K R]
    {H : ℤ → C → Prop} {J : Increasing K R} {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C}

namespace Free

/-- Regular homogeneous systems with a pairing in some bounded degree. -/
def BoundedPairing (K : Type) [Field K] [Algebra K C] (H : ℤ → C → Prop) : Prop :=
  ∀ (d : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] (r : σ → C),
    System K H d r → Chain r ∅ ∧ ∃ n : ℕ, n ≤ (d-1)*Fintype.card σ ∧ PairingAt K r H n

theorem RegularPairing.bounded (h : RegularPairing K H) : BoundedPairing K H := by
  intro d σ hσ hd r P
  obtain ⟨hr,hp⟩ := h d σ r P
  exact ⟨hr,_,le_rfl,hp⟩

theorem bounded_presentation [IsAlgClosed K] [Nontrivial C] [Algebra.FiniteType K C]
    (G : Grading (algebraMap K C) H) (hc : Connected K H) (hs : BoundedPairing K H) :
    ∃ (d : ℕ) (σ B : Type) (_ : Fintype σ) (_ : Fintype B)
      (w : B → ℕ) (r : σ → C) (g : B → C), Presentation K H d w r g ∧ Symmetric w := by
  classical
  obtain ⟨d,σ,hσ,r,hp⟩ := system_exists G hc
  obtain ⟨hr,n,hn,hb⟩ := hs d σ r hp
  let := hp.finite_residue
  obtain ⟨B,hB,w,g,P,hw⟩ := presentation_of_pairing_le G hp.pos hp.degree hr hb hn
  exact ⟨d,σ,B,hσ,hB,w,r,g,P,hw⟩

end Free

namespace Transfer.Height

open Injective
variable [IsDomain C] (E : Height K J H) (G : Grading (algebraMap K C) H)

include E G in
theorem gorenstein_of_presentation [Fintype σ] [Fintype B]
    (P : Presentation K H d w r g) (hw : Symmetric w) : Gorenstein R := by
  let := Transfer.Associated.domain E.equiv E.bottom
  obtain ⟨s,u,U⟩ := E.lifts P
  let Q := U.presentation P G
  let := (aeval (R := K) s).toRingHom.toAlgebra
  have hm (f : Poly σ K) : algebraMap (Poly σ K) R f = aeval s f := rfl
  obtain ⟨b,τ,ht⟩ := hw
  let e := LinearEquiv.ofBijective (Coind.adjoint (A := R) (Q.linearCoord hm b))
    (Q.adjoint_of_surjective hm (U.pairing_surjective P G ht))
  exact ⟨Q.noetherian,_,Injective.equiv e
    (Coind.bound (Q.moduleBasis hm) (Injective.polynomial K σ (Poly σ K)))⟩

include E G in
theorem gorenstein [IsAlgClosed K] [Algebra.FiniteType K C]
    (hc : Connected K H) (hs : BoundedPairing K H) : Gorenstein R := by
  obtain ⟨d,σ,B,hσ,hB,w,r,g,P,hw⟩ := bounded_presentation G hc hs
  exact E.gorenstein_of_presentation G P hw

end Transfer.Height
end CharTwo.Vertex
