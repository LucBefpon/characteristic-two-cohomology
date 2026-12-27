import PhaseTwo.LineRingField

/-! # A coefficient-by-coefficient criterion for integration over a reduced algebra -/
namespace PhaseTwo.LineRing
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
attribute [local instance] polynomial_reduced
variable [CharP K 2]

theorem square_of_even (K : Type) [Field K] [CharP K 2] [Algebra K R] (f : R[X])
    (hd : ∀ n, f.coeff (n*2+1) = 0) (he : ∀ n, ∃ c, c^2 = f.coeff (n*2)) :
    ∃ g : R[X], g^2 = f := by
  have term (i : ℕ) : ∃ g : R[X], g^2 = C (f.coeff i) * X^i := by
    have hh : i = (i/2)*2 ∨ i = (i/2)*2+1 := by omega
    rcases hh with h|h
    · obtain ⟨c,hc⟩ := he (i/2)
      refine ⟨C c * X^(i/2),?_⟩
      rw [mul_pow,← _root_.map_pow,← pow_mul,hc,← h]
    refine ⟨0,?_⟩
    rw [h,hd,map_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  have sums (s : Finset ℕ) : ∃ g : R[X], g^2 = ∑ i ∈ s, C (f.coeff i) * X^i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x,hx⟩ := term i
      obtain ⟨y,hy⟩ := ih
      exact ⟨x+y,by rw [AffineGroup.add_sq K,hx,hy,Finset.sum_insert hi]⟩
  exact f.as_sum_range_C_mul_X_pow.symm ▸ sums (Finset.range (f.natDegree+1))

theorem coeff_sq (K : Type) [Field K] [CharP K 2] [Algebra K R] [IsReduced R] (f : R[X]) (n : ℕ) :
    (f^2).coeff (n*2) = (f.coeff n)^2 := by
  apply detects (K := K)
  intro L _ _ _ _ v
  change v.toRingHom _ = v.toRingHom _
  rw [← coeff_map,Polynomial.map_pow,LineField.coeff_square,coeff_map,_root_.map_pow]

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [Algebra.FiniteType K A]
variable (red : G.Reductive) (p : G.Cone →ₐ[K] R) [IsReduced R]

theorem odd_vanishes (b : G.Involutions) (n : ℕ) :
    (ray p (forward red b)).coeff (n*2+1) = 0 := by
  apply detects (K := K)
  intro L _ _ _ _ v
  obtain ⟨x,hx⟩ := (LineFamily.vectors red L).surjective (v.comp p)
  rw [map_zero]
  change v.toRingHom _ = _
  rw [← coeff_map]
  change (((mapAlgHom v).comp (ray p)) _).coeff _ = _
  rw [ray_map,← hx,field_ray,forward_field]
  exact LineField.odd_vanishes _ _ _ _

def coefficient (b : G.Involutions) (n : ℕ) : R :=
  (ray p (forward red b)).coeff (n*2)

theorem criterion :
    (∃! q, Paired red (ray p) q) ↔ ∀ b n, ∃ c : R, c^2 = coefficient red p b n := by
  rw [group_exists]
  constructor
  · intro h b n
    obtain ⟨f,hf⟩ := h b
    exact ⟨f.coeff n,by rw [coefficient,← hf,coeff_sq (K := K)]⟩
  exact fun h b => square_of_even K _ (odd_vanishes red p b) (h b)

theorem perfect [PerfectRing R 2] : ∃! q, Paired red (ray p) q :=
  (criterion red p).mpr fun _ _ => PerfectRing.bijective_frobenius.surjective _

end
end PhaseTwo.LineRing
