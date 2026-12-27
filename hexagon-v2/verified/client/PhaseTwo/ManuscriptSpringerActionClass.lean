import PhaseTwo.ManuscriptSpringerTrivial
import PhaseTwo.ManuscriptPicardGeometricCover

/-!
# Character classification from the geometric Springer resolution
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

namespace Descent
open CharTwo.AffineGroup.Point Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

open CharTwo.PhaseTwo.AC PhaseTwo.ManuscriptPicard
open CharTwo.AffineGroup.Flag.Data.ExtremeOrbit

variable [Algebra.FiniteType K A] [IsAlgClosed L] [Fact p.Prime] [CharP K p]

theorem paths (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (g : Geometry d) (hp : _root_.commutator (G.Point L) = ⊤) : Paths (G.extendField L) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let e := G.restrictPoint L L
  have h := DerivedCover.perfect_quotient e.symm.toMonoidHom e.symm.surjective hp
  have hh := generated_closed (p := p) (hs.extend L) h
  apply Paths.of_generators _ hh
  intro x hx
  obtain ⟨y,hy⟩ := (CrossSection.unipotent_iff p (hs.extend L) g x).mp hx
  refine ⟨(conjugate y⁻¹).point (arc hy),?_,?_⟩
  · change specializeAt 0 _ = _
    rw [conjugate_path,arc_zero,mul_one,inv_mul_cancel]
  change specializeAt 1 _ = _
  rw [conjugate_path,at_one,inv_inv]
  simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]

variable {N : AffineGroup K C} [Algebra.IsAlgebraic K L] [IsDomain B]
    [IsDomain (L ⊗[K] B)] [IsIntegrallyClosed (L ⊗[K] B)]
    [IsDomain (Coord p G)] [IsDomain (L ⊗[K] Coord p G)]
    {M : Action N (Coord p G)} {f : B →ₐ[K] Coord p G}

theorem classify (hs : SmoothConnected G) (g : Geometry d) (hc : Function.Bijective (restriction d))
    (h : M.Quotient f) (ho : M.Over f) (ht : M.Fibers f) (hf : M.Free)
    (hd : Diagonal (N.extendField L)) (hm : M.DenseMotions f L) :
    ∃ φ : ClassGroup B ≃* Characters N,
      ∀ x χ, φ x = χ ↔ (Action.grading h (identity p G) (units hs g)).Classifies x χ := by
  obtain ⟨m⟩ := hd.mean
  apply Grading.classification _
    ((Action.difference ho ht hf).strong m.descend h (identity p G) (units hs g))
  intro I J hij
  obtain ⟨u,v,he⟩ := trivial hs g hc hij f.toRingHom
  obtain ⟨τ,_,x,y,hxy⟩ := traced hij f.toRingHom he
  obtain ⟨χ,hχ,hχ'⟩ := Action.weights_of_frame (x := x) (y := y) (u := u) (v := v)
    (identity p G) hm h.1 ho hxy (fun i j => ⟨_,he i j⟩)
  exact ⟨χ,Grading.paired hij u v hχ hχ' he⟩

end Descent

end
end PhaseTwo.ManuscriptSpringer
