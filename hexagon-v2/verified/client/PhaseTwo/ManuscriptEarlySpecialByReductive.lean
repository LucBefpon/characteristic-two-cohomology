import PhaseTwo.ManuscriptEarlySpecialByDiagonal
import PhaseTwo.ResidualReductive

/-! # Reductivity of the scalar quotient -/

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

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open scoped TensorProduct
namespace ByScalars
variable (K) (h : p ∣ n+1) [Algebra K R]

theorem radical : NoUnipotent (quotientGroup K h) := by
  intro U hn hu
  apply (Subgroup.eq_bot_iff_forall U).mpr
  intro t ht
  obtain ⟨g,rfl⟩ := surjective K h t
  obtain ⟨r,hr⟩ := hu _ ht
  obtain ⟨u,hu',he⟩ := (kernel K h _).mp ((map_pow _ g _).trans hr)
  let x := points K n K g
  have hd := diagonal h hn hu ht
  have ei (i : I n) : x i i ^ (2^r : ℕ) = ↑u := by
    rw [← diag_pow hd]
    rw [← map_pow,he,scale_entry K u (powered h hu'),ite_eq_left rfl]
  have hx : x 0 0 ≠ 0 := fun e => u.ne_zero ((ei 0).symm.trans (by
    rw [e,zero_pow (by positivity : (2 ^ r : ℕ) ≠ 0)]))
  let z := Units.mk0 (x 0 0) hx
  have hz : z^p = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    apply iterateFrobenius_inj K 2 r
    change (x 0 0 ^ p) ^ (2^r : ℕ) = (1 : K) ^ (2^r : ℕ)
    rw [← pow_mul,mul_comm,pow_mul,ei,← Units.val_pow_eq_pow_val,hu',Units.val_one,one_pow]
  apply (kernel K h g).mpr
  refine ⟨z,hz,?_⟩
  apply (points K n K).injective
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [scale_entry K z (powered h hz)]
  split
  · next e =>
      subst j
      exact iterateFrobenius_inj K 2 r ((ei i).trans (ei 0).symm)
  · next hne => exact hd i j hne

theorem reductive : letI := finite_type K h; (quotientGroup K h).Reductive := by
  let := finite_type K h
  let := (Special.reductive K n).domain
  exact PhaseTwo.Residual.reductive (radical K h)

end ByScalars

end
end PhaseTwo.Manuscript.Special
