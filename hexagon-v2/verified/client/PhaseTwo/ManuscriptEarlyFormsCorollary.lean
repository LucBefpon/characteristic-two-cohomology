import PhaseTwo.ManuscriptEarlyFormsInverse
import PhaseTwo.ManuscriptEarlyFormsRootPin
import Extension.FaceData

/-! # The complex invariant forms in Corollary 11.1 -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {m n : ℤ}

open CharTwo.Extension.FaceData
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
  {M : Type} [AddCommGroup M] [Module L M]

/-- The invariant form of any irreducible rational representation with the
indicated highest weight on a realization of the same based root datum. -/
theorem corollary11_1 (red : G.Reductive) (e : Match d E) (sm : H.Smooth)
    (cartan : Cartan E) (i : d.Λ) (V : H.Representation M) (v : M)
    (hi : Highest E V (e.wt i.val) v) (hir : SimpleAction V.onPoints) :
    ∃ Q : M →ₗ[L] Module.Dual L M, Form V Q ∧
      (Even (d.degree i.val) → ∀ x y, Q x y = Q y x) ∧
      (Odd (d.degree i.val) → ∀ x, Q x x = 0) := by
  obtain ⟨hs,hr,hex,⟨w⟩⟩ := reductive_root_hypotheses d red
  have geom : Geometry E := ⟨cartan,sm,H.separating_of_reduced,e.reduced hr⟩
  obtain ⟨P⟩ := geom.pins
  obtain ⟨Q,hQ,h⟩ := e.signed P hs hex w.involutive geom i.property.1 hi hir
  refine ⟨Q,hQ,fun he x y => ?_,fun ho x => ?_⟩
  · simpa only [Match.sign_even he,one_mul] using h x y
  have he := h x x
  rw [Match.sign_odd ho,neg_one_mul] at he
  have hz : (2:L) * Q x x = 0 := (two_mul _).trans (eq_neg_iff_add_eq_zero.mp he)
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

end
end PhaseTwo.Manuscript.Forms
