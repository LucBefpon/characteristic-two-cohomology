import PhaseTwo.ManuscriptChowCycles

/-!
# A component meeting an isolated fiber has bounded transcendence degree
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra
variable [Algebra F A] [Algebra F B]

theorem trdeg_finite [IsDomain A] [IsDomain B] (f : A →ₐ[F] B)
    (hi : Function.Injective f) (hf : f.toRingHom.Finite) :
    trdeg F B = trdeg F A := by
  let := f.toAlgebra
  let : Module.Finite A B := hf
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  let : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  rw [← trdeg_add_eq F A (A := B),show trdeg A B = 0 from trdeg_eq_zero,add_zero]

theorem affine_height (E : Type) [Field E] [IsAlgClosed E] [Algebra E B] [IsDomain B]
    [h : Algebra.FiniteType E B] (M : Ideal B) [M.IsMaximal] (l : List B)
    (hm : ∀ y ∈ l, y ∈ M)
    (hiso : ∀ P : Ideal B, P.IsPrime → P < M → (∀ y ∈ l, y ∈ P) → False) :
    trdeg E B ≤ l.length := by
  let := Algebra.FiniteType.isNoetherianRing E B
  obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  rw [MvPolynomial.aeval_unique f] at hf
  obtain ⟨σ,_,w,_,hi,hfin⟩ :=
    Vertex.Normalize.normalize (f ∘ MvPolynomial.X) (⊤ : Submodule E B) (fun _ => trivial) hf
  let i := MvPolynomial.aeval (R := E) w
  have hd := (Local.finite_point_dim i.toRingHom hi hfin M).1
  obtain ⟨p,hp,he⟩ := (Local.le_at_dim_iff M (n := Nat.card σ)).mp hd.ge
  have hl : Nat.card σ ≤ l.length := by
    rw [← hp]
    by_contra! hh
    obtain ⟨P,hP,hPM,_,hx⟩ := cut_list ⟨M,inferInstance⟩ l hm p he hh
    exact hiso P hP hPM hx
  rw [trdeg_finite i hi hfin,MvPolynomial.trdeg_of_isDomain]
  simpa [Nat.card_eq_fintype_card] using (Nat.cast_le (α := Cardinal.{0}) |>.mpr hl)

end
end PhaseTwo.ManuscriptChow
