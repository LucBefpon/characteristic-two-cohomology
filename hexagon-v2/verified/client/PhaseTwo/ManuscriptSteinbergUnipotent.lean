import PhaseTwo.ManuscriptSteinbergConjugate

/-! # Unipotence and conjugacy into the positive contracted subgroup -/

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

namespace Flags

variable {T : G.Torus r} {η : Lattice r} {u : G.Point K}

theorem torus_order (p : ℕ) [Fact p.Prime] [CharP K p] (v : TorusPoints K r)
    {n : ℕ} (hv : v ^ (p^n : ℕ) = 1) : v = 1 := by
  funext i
  apply Units.ext
  have he := congrArg (fun t : TorusPoints K r => (t i : K)) hv
  simp only [Pi.pow_apply,Units.val_pow_eq_pow_val,Pi.one_apply,Units.val_one] at he
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show ((v i : K)-1)^(p^n : ℕ) = 0 by
    rw [difference_power (K := K),he,sub_self]))

theorem of_half [Infinite K] [Fact p.Prime] [CharP K p] (hu : u ∈ T.half η)
    (hx : Power p u) : u ∈ T.rising η := by
  let b : T.half η := ⟨u,hu⟩
  obtain ⟨n,hn⟩ := hx
  have he : b ^ (p^n : ℕ) = 1 := Subtype.ext hn
  apply (Torus.projection_kernel (T := T) (η := η) rfl b).mp
  apply torus_order p _ (n := n)
  rw [← map_pow,he,map_one]

open Polynomial

theorem rising_power [Infinite K] [Algebra.FiniteType K A] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hu : u ∈ T.rising η) : Power p u := by
  apply TraceFiber.power
  intro V _ _ ρ ι _ _ b
  let a := PhaseTwo.Manuscript.ClassFunctions.trace ρ b
  obtain ⟨q,hq,h⟩ := (show T.Collapses η u from hu) a
  have hc : q = C (u.eval a) := by
    apply poly_units_ext
    intro z
    rw [h,T.flow_eq,eval_C]
    exact trace_class ρ b _ _
  have he : u.eval a = (Fintype.card ι : K) := by
    rw [hc,eval_C] at hq
    exact hq.trans (tr_counit ρ b)
  rw [← he]
  unfold a PhaseTwo.Manuscript.ClassFunctions.trace
  rw [map_sum,Matrix.trace]
  rfl

end Flags

/-- Every point has a conjugate in the positive half. Its torus projection
is trivial exactly on the p-power locus. -/
theorem unipotent_iff [IsAlgClosed K] [Algebra.FiniteType K A] (p : ℕ)
    [Fact p.Prime] [CharP K p] (hs : SmoothConnected G) (g : Geometry d) (x : G.Point K) :
    Power p x ↔ ∃ y : G.Point K, y⁻¹*x*y ∈ F.T.rising d.twiceRho := by
  let := hs.domain p
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := Flags.conjugate_half hs.connected g x
    exact ⟨y,Flags.of_half hy (by simpa only [inv_inv] using hx.conjugate y⁻¹)⟩
  rintro ⟨y,hy⟩
  have h := (Flags.rising_power p hy).conjugate y
  simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using h

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
