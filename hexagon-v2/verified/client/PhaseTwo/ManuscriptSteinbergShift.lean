import PhaseTwo.ManuscriptSteinbergMinor

/-! # Off-diagonal root entries strictly shift the weight -/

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

namespace Highest
variable (V : Highest F) (S : Finset V.I)

def ClosedFor (a : F.P) : Prop :=
  ∀ i j, j ∈ S → ∀ n : ℤ, 0 < n → V.wt i = V.wt j + n • a → i ∈ S

def IsCut (d : F.Data) : Prop := ∀ a ∈ d.roots, V.ClosedFor S a

variable [Infinite K] {a : F.P}

theorem off_diagonal (q : F.Parameter a) {i j : V.I} (hij : i ≠ j)
    (z : K) (h : V.mat (q.u z) i j ≠ 0) :
    ∃ n : ℤ, 0 < n ∧ V.wt i = V.wt j + n • a := by
  by_contra! he
  have hp : V.poly q 1 i j = 0 := by
    ext n
    rw [Polynomial.coeff_zero]
    by_cases hn : n = 0
    · rw [hn,Polynomial.coeff_zero_eq_eval_zero,V.poly_eval,q.zero,mul_one,map_one,
        Matrix.one_apply_ne hij]
    by_contra hc
    exact he (n:ℤ) (by omega) (V.weight q Implements.one i j n hc)
  rw [← mul_one (q.u z),← V.poly_eval,hp,Polynomial.eval_zero] at h
  exact h rfl

theorem root_right (hc : V.ClosedFor S a) (q : F.Parameter a) (g : G.Point K) (z : K) :
    (g * q.u z).eval (V.minor S) = g.eval (V.minor S) := by
  have hm (b : G.Point K) (t : K) :
      (b * q.u t).eval (V.minor S) = b.eval (V.minor S) * (q.u t).eval (V.minor S) := by
    refine V.minor_mul S _ _ (fun _ j _ hj i hi => ?_)
    by_contra hn
    obtain ⟨n,hp,he⟩ := V.off_diagonal q (show i ≠ j from fun e => hi (e.symm ▸ hj)) t
      (mul_ne_zero_iff.mp hn).2
    exact hi (hc _ _ hj _ hp he)
  rw [hm,V.minor_root S q (fun t => hm _ _) z,mul_one]

theorem root_left (hc : V.ClosedFor S a) (q : F.Parameter (-a)) (g : G.Point K) (z : K) :
    (q.u z * g).eval (V.minor S) = g.eval (V.minor S) := by
  have hm (b : G.Point K) (t : K) :
      (q.u t * b).eval (V.minor S) = (q.u t).eval (V.minor S) * b.eval (V.minor S) := by
    refine V.minor_mul S _ _ (fun i _ hi _ j hj => ?_)
    by_contra hn
    obtain ⟨n,hp,he⟩ := V.off_diagonal q (show i ≠ j from fun e => hj (e ▸ hi)) t
      (mul_ne_zero_iff.mp hn).1
    rw [smul_neg,← sub_eq_add_neg] at he
    exact hj (hc _ _ hi _ hp (sub_eq_iff_eq_add.mp he.symm))
  rw [hm,V.minor_root S q (fun t => hm _ _) z,one_mul]


end Highest

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
