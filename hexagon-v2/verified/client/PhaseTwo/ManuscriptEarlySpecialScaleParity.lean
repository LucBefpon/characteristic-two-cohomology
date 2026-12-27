import PhaseTwo.ManuscriptEarlySpecialScaleMiddle

/-! # Even and odd parts over the square subalgebra -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Spin
open PhaseTwo.Manuscript.Hull
variable {s : ℕ} (h : 2*s = n+1)

abbrev even (n : ℕ) [NeZero n] := (sq K n).range

def shifted (σ : Equiv.Perm (I n)) : Cup K n :=
  (onCup K n).act (permPt K σ) (middleLift K h)

def odd : Submodule (even K n) (Cup K n) :=
  Submodule.span (even K n) (Set.range (shifted K h))

theorem shifted_mul (σ τ : Equiv.Perm (I n)) :
    shifted K h σ * shifted K h τ ∈ even K n := by
  obtain ⟨a,ha,ea⟩ := read_permuted K h σ
  obtain ⟨b,hb,eb⟩ := read_permuted K h τ
  refine ⟨mixed h (Matrix.of (z K n)) ha hb,readCup_injective K ?_⟩
  change readCup K n (sq K n (mixed h (Matrix.of (z K n)) ha hb)) = _
  rw [read_square,map_mul,shifted,shifted,ea,eb,middle_mul]

theorem odd_odd {x y : Cup K n} (hx : x ∈ odd K h) (hy : y ∈ odd K h) :
    x*y ∈ even K n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨τ,rfl⟩ := hy
      exact shifted_mul K h σ τ
    | zero => rw [mul_zero];exact (even K n).zero_mem
    | add a b _ _ ha hb => rw [mul_add];exact (even K n).add_mem ha hb
    | smul a b _ hb => rw [mul_smul_comm];exact (even K n).mul_mem a.property hb
  | zero => rw [zero_mul];exact (even K n).zero_mem
  | add a b _ _ ha hb => rw [add_mul];exact (even K n).add_mem ha hb
  | smul a b _ hb => rw [smul_mul_assoc];exact (even K n).mul_mem a.property hb

theorem even_odd {x y : Cup K n} (hx : x ∈ even K n) (hy : y ∈ odd K h) :
    x*y ∈ odd K h := (odd K h).smul_mem (⟨x,hx⟩ : even K n) hy

theorem scale_even {x : Cup K n} (hx : x ∈ even K n) : ScalarWeight (onCup K n) 0 x := by
  obtain ⟨a,rfl⟩ := hx
  exact scale_sq K a

theorem scale_odd {x : Cup K n} (hx : x ∈ odd K h) : ScalarWeight (onCup K n) s x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨σ,rfl⟩ := hy
    exact (scale_middle K h).move _
  | zero => exact ScalarWeight.zero
  | add a b _ _ ha hb => exact ha.add hb
  | smul a b _ hb =>
    have he := (scale_even K a.property).mul hb
    rw [zero_add] at he
    exact he

end
end PhaseTwo.Manuscript.Special
