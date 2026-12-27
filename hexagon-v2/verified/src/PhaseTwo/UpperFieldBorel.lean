import PhaseTwo.UpperFieldFlag
import CharTwo.Main
import CharTwo.SymbolBorelConjugate

/-! # Realizing any Borel as the positive side of a marked flag -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ} {σ : K ≃+* K}

def conjugating (g : G.Point K) : Transport (RingEquiv.refl K) G G where
  points := MulAut.conj g
  fromTarget b := by
    refine ⟨(conjugate g⁻¹).pull b,fun x => ?_⟩
    change (g * x * g⁻¹).eval b = x.eval _
    rw [← Hom.point_eval,conjugate_at,inv_inv]
  toTarget a := by
    refine ⟨(conjugate g).pull a,fun x => ?_⟩
    change (g * x * g⁻¹).eval _ = x.eval _
    rw [← Hom.point_eval,conjugate_at,← mul_assoc,inv_mul_cancel_left,
      inv_mul_cancel_right]

theorem borel_flag [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) {P : Subgroup (G.Point K)} (hp : G.Borel P) :
    ∃ F : G.Flag, F.plus = P := by
  let := red.domain
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨g,hg⟩ := hp.conjugate F.positive
  refine ⟨(conjugating g).flag F,Subgroup.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := (conjugating g).points.surjective x
  rw [Transport.flag_plus,hg]
  change _ ↔ g⁻¹ * (g * x * g⁻¹) * g ∈ F.plus
  rw [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]

end PhaseTwo.UpperField
