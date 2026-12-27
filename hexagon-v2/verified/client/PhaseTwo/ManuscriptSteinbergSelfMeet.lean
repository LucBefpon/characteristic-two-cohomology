import PhaseTwo.ManuscriptSteinbergSelfTest
import CharTwo.LocalLeviFlag
import CharTwo.VertexTorusStructure

/-! # Conjugating two tori into commuting position in odd characteristic -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

open scoped commutatorElement

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [IsAlgClosed K] [Algebra.FiniteType K A] {r s : ℕ}

theorem meet [IsDomain A] (p : ℕ) [Fact p.Prime] [CharP K p] (hp : p ≠ 2)
    (T : G.Torus r) (S : G.Torus s) :
    ∃ g : G.Point K, ∀ t u, Commute (g⁻¹*T.τ t*g) (S.τ u) := by
  have hodd : (-1 : Kˣ) ≠ 1 := by
    intro he
    have h : (-1 : K) = 1 := congrArg Units.val he
    have h' : ((2:ℕ) : K) = 0 := by rw [Nat.cast_ofNat,← one_add_one_eq_two]; exact (neg_eq_iff_add_eq_zero.mp h)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff K p 2).mp h'))
  obtain ⟨m,t,ht,ht'⟩ := test_element hodd T
  obtain ⟨n,u,hu,hu'⟩ := test_element hodd S
  obtain ⟨B,hB,hT⟩ := T.solvable_range.in_borel
  obtain ⟨C,hC,hS⟩ := S.solvable_range.in_borel
  obtain ⟨g,hg⟩ := hB.conjugate hC
  have hc (x) (hx : x ∈ C) (y) (hy : y ∈ C) : ∃ d : ℕ, Odd d ∧ ⁅x,y⁆^d = 1 := by
    obtain ⟨k,hk⟩ := FlagImage.comm_power p hC.1 x y hx hy
    exact ⟨p^k,((Fact.out : p.Prime).odd_of_ne_two hp).pow,hk⟩
  obtain ⟨a,_,ha⟩ := align m n C hc (g⁻¹*T.τ t*g) (S.τ u)
    ((hg _).mp (hT ⟨t,rfl⟩)) (hS ⟨u,rfl⟩)
    (by rw [conj_pow',← map_pow,ht,map_one,mul_one,inv_mul_cancel])
    (by rw [← map_pow,hu,map_one])
  let b := g*a
  have htu : Commute (b⁻¹*T.τ t*b) (S.τ u) := by
    simpa only [b,mul_inv_rev,mul_assoc] using ha
  refine ⟨b,fun v w => ?_⟩
  have htw := (hu' _ htu.symm w).symm
  have htw' : Commute (T.τ t) (b*S.τ w*b⁻¹) := by
    simpa only [conjugate_at,inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]
      using htw.map (conjugate b⁻¹).point
  simpa only [conjugate_at,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
    using (ht' _ htw' v).map (conjugate b).point

theorem meet_in (p : ℕ) [Fact p.Prime] [CharP K p] (hp : p ≠ 2)
    {H : Subgroup (G.Point K)} (hh : G.Closed (H : Set (G.Point K)))
    (hc : G.Connected (H : Set (G.Point K)))
    (T : G.Torus r) (S : G.Torus s) (ht : T.τ.range ≤ H) (hs : S.τ.range ≤ H) :
    ∃ g ∈ H, ∀ t u, Commute (g⁻¹*T.τ t*g) (S.τ u) := by
  let := Hull.domain H hc
  obtain ⟨g,hg⟩ := meet p hp (Hull.torus H T ht) (Hull.torus H S hs)
  refine ⟨Hull.embed H g,(Hull.rational H hh).le ⟨g,rfl⟩,fun t u => ?_⟩
  have he := (hg t u).map (Hull.embed H)
  rw [map_mul,map_mul,map_inv] at he
  exact he

end Centralizer

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
