import PhaseTwo.ManuscriptEarlySpecialByFinite

/-! # The scheme kernel is the prescribed group of scalar matrices -/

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

theorem kernel (g : (group K n).Point R) :
    (projection K h).point g = 1 ↔ ∃ u : Rˣ, u^p = 1 ∧ g = scale K n u := by
  rw [proj_ker]
  constructor
  · intro hk
    let a := entry K n 0 0
    have e (i j : I n) : g.eval (entry K n i j) * (g⁻¹).eval a =
        if i = j then 1 else 0 := by
      have he := hk _ (pair K h i j 0 0)
      rw [map_mul,map_mul,← Point.inv_eval,← Point.inv_eval,inv_one,← points_entry (x := 1),
        ← points_entry (j := 0) (x := 1),map_one] at he
      refine he.trans ?_
      change (1 : MatrixN n R) i j * (1 : MatrixN n R) 0 0 = _
      rw [Matrix.one_apply,Matrix.one_apply,ite_eq_left rfl,mul_one]
    have he : g.eval a * (g⁻¹).eval a = 1 := (e 0 0).trans (ite_eq_left rfl)
    let u : Rˣ := ⟨g.eval a,(g⁻¹).eval a,he,(mul_comm _ _).trans he⟩
    have hu : u^p = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      have hp := hk _ (power K h 0 0)
      rw [map_pow,map_pow,← points_entry (x := 1),map_one] at hp
      exact hp.trans (by simp)
    refine ⟨u,hu,?_⟩
    apply (points K n R).injective
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [scale_entry K u (powered h hu),points_entry]
    calc
      _ = g.eval (entry K n i j) * (g⁻¹).eval a * (u : R) := by
        rw [mul_assoc,show (g⁻¹).eval a * (u : R) = 1 from u.inv_mul,mul_one]
      _ = _ := by rw [e,ite_mul,one_mul,zero_mul]
  rintro ⟨u,hu,rfl⟩ x hx
  simpa only [one_mul] using hx R 1 u hu

end ByScalars

end
end PhaseTwo.Manuscript.Special
