import PhaseTwo.ManuscriptPicardCompoundComodule

/-!
# Support of the full character fibre

Over any field of positive characteristic, the full trace equations
detect unipotence. Only one faithful representation and its finitely
many exterior powers are used in the proof.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

namespace Compound

variable {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (ρ : G.Representation V) (b : Module.Basis ι K V)

theorem traces {x : G.Point R} (hx : TraceFiber x) (k : ℕ) :
    (matrix k (ρ.pointMatrix b R x)).trace = (Fintype.card (Index ι k) : R) := by
  let h := (of_representation b ρ).compound k
  let e := Pi.basisFun K (Index ι k)
  have he := hx _ (represent e h) _ e
  rw [represent_matrix] at he
  change ((matrix k (ρ.pointMatrix b A G.generic)).map x.eval.toRingHom).trace = _ at he
  rw [← natural] at he
  exact he

include b in
theorem bound [Fact p.Prime] [CharP K p] (hr : ρ.MatrixEmbedding)
    {x : G.Point R} (hx : TraceFiber x) : Power p x := by
  obtain ⟨n,hn⟩ := nilpotent _ (traces ρ b hx)
  have hle : n ≤ p^n := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n)
  have he := pow_eq_zero_of_le hle hn
  rw [difference_power (K := K) (ρ.pointMatrix b R x) n,← map_pow,sub_eq_zero] at he
  exact ⟨n,hr.onTests.point_injective b (he.trans (map_one _).symm)⟩

end Compound

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]

theorem TraceFiber.power {x : G.Point R} (hx : TraceFiber x) : Power p x := by
  obtain ⟨V,_,ρ,hρ,_⟩ := G.closed_linear_realization
  exact Compound.bound ρ (Module.finBasis K V) hρ hx

theorem trace_iff_power [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP K p] (x : G.Point R) :
    TraceFiber x ↔ Power p x := ⟨TraceFiber.power,Power.trace⟩

end PhaseTwo.ManuscriptPicard.Unipotent
