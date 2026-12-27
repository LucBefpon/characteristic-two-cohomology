import PhaseTwo.ManuscriptSteinbergData

/-! # Weight selection for a single factor of the Steinberg product -/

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
variable {D : System d}
open Polynomial

namespace Highest
variable (V : Highest F)

theorem mat_left (t : TorusPoints K F.rank) (x : G.Point K) (i j : V.I) :
    V.mat (F.T.τ t * x) i j = (character (V.wt i) t : K) * V.mat x i j := by
  rw [map_mul,Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [V.torus,ite_eq_left rfl]
  · intro k _ hk
    rw [V.torus,ite_eq_right (Ne.symm hk),zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem mat_right (t : TorusPoints K F.rank) (x : G.Point K) (i j : V.I) :
    V.mat (x * F.T.τ t) i j = (character (V.wt j) t : K) * V.mat x i j := by
  rw [map_mul,Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [V.torus,ite_eq_left rfl,mul_comm]
  · intro k _ hk
    rw [V.torus,ite_eq_right hk,mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable [Infinite K] {a : F.P} (q : F.Parameter a) (n : G.Point K)

/-- Root polynomial followed by a fixed point. -/
def poly (i j : V.I) : K[X] :=
  (q.path * Point.extend (Algebra.ofId K K[X]) n).eval (V.ρ.entry V.b i j)

theorem poly_eval (i j : V.I) (z : K) :
    (V.poly q n i j).eval z = V.mat (q.u z * n) i j := by
  have he : Point.specializeAt z (Point.extend (Algebra.ofId K K[X]) n) = n := by
    apply Point.ext
    apply AlgHom.ext
    intro x
    rw [Point.specializeAt_eval]
    change (algebraMap K K[X] (n.eval x)).eval z = n.eval x
    rw [Polynomial.algebraMap_eq,eval_C]
  rw [poly,← Point.specializeAt_eval,map_mul,q.path_at,he]
  rfl

theorem weight {n : G.Point K} {w : Module.End ℤ F.P} (hn : F.Implements n w)
    (i j : V.I) (m : ℕ) (hm : (V.poly q n i j).coeff m ≠ 0) :
    V.wt i = w (V.wt j) + (m : ℤ) • a := by
  by_contra he
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) he
  obtain ⟨s,hs,hw⟩ := hn t
  have hx (z : K) : F.T.τ t * (q.u z * n) =
      q.u ((character a t : K)*z) * n * F.T.τ s := by
    rw [← q.scales,← hs]
    group
  let P := V.poly q n i j
  have hp : C (character (V.wt i) t : K) * P =
      C (character (w (V.wt j)) t : K) * P.comp (C (character a t : K) * X) := by
    apply Polynomial.funext
    intro z
    rw [eval_mul,eval_C,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,hw]
    dsimp only [P]
    rw [V.poly_eval,V.poly_eval,
      ← V.mat_left,← V.mat_right,hx]
  have hc := congrArg (fun p : K[X] => p.coeff m) hp
  simp only [coeff_C_mul,comp_C_mul_X_coeff] at hc
  apply ht
  apply Units.ext
  rw [character_add,character_smul,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val]
  apply mul_right_cancel₀ hm
  rw [mul_assoc,mul_comm (_ ^ m)]
  exact hc

end Highest

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
