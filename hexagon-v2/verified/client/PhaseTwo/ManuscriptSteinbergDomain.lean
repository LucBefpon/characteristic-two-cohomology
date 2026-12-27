import PhaseTwo.ManuscriptSteinbergUnipotent
import PhaseTwo.ManuscriptPicardFlagOrbit

/-! # Irreducibility of the full reduced unipotent variety in arbitrary positive characteristic -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

variable [IsAlgClosed K] [Algebra.FiniteType K A]

namespace Flags

def transport (u : G.Point K) (a : A) : A :=
  (G.generic * base A u * G.generic⁻¹).eval a

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem transport_apply (u y : G.Point K) (a : A) :
    y.eval (transport u a) = (y*u*y⁻¹).eval a := by
  rw [transport,← Point.extend_eval,map_mul,map_mul,map_inv,extend_generic,extend_base]
  rfl

variable [Fact p.Prime] [CharP K p]

theorem detects_factor (hs : SmoothConnected G) (g : Geometry d) {a : A}
    (ha : a ∉ ideal p G) :
    ∃ u ∈ F.T.rising d.twiceRho, transport u a ≠ 0 := by
  by_contra! hn
  apply ha
  apply Incidence.ideal_of_closed_points (L := K)
  intro x hx
  obtain ⟨y,hy⟩ := (unipotent_iff p hs g x).mp hx
  have he := transport_apply (y⁻¹*x*y) y a
  rw [hn _ hy,map_zero,mul_assoc y,mul_inv_cancel_right,mul_inv_cancel_left] at he
  exact he.symm

theorem prime (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G) (g : Geometry d) :
    (ideal p G).IsPrime := by
  let := hs.domain p
  let := Algebra.FiniteType.isNoetherianRing K A
  let U := F.T.rising d.twiceRho
  have hp := (F.T.rising_connected d.twiceRho).prime
  refine ⟨fun he => one_ne_zero (α := K) ?_,fun {a b} hab => ?_⟩
  · have hz := (show (1:A) ∈ ideal p G by rw [he]; trivial) K 1 (Power.one p)
    rwa [map_one] at hz
  by_contra! hn
  obtain ⟨u,hu,ha⟩ := detects_factor hs g hn.1
  obtain ⟨v,hv,hb⟩ := detects_factor hs g hn.2
  apply mul_ne_zero ha hb
  apply g.separating
  intro y
  rw [map_mul,transport_apply,transport_apply,map_zero]
  have hz : (conjugate y⁻¹).pull a * (conjugate y⁻¹).pull b ∈ vanishIdeal (U : Set (G.Point K)) := by
    intro z hz'
    rw [← map_mul,← Hom.point_eval,conjugate_at,inv_inv]
    exact hab K _ ((rising_power p hz').conjugate y)
  rcases hp.mem_or_mem hz with h|h
  · have he := h u hu
    rw [← Hom.point_eval,conjugate_at,inv_inv] at he
    rw [he,zero_mul]
  have he := h v hv
  rw [← Hom.point_eval,conjugate_at,inv_inv] at he
  rw [he,mul_zero]

end Flags

theorem domain (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G) (g : Geometry d) :
    IsDomain (Coord p G) := by
  let := Flags.prime p hs g
  exact inferInstance

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
