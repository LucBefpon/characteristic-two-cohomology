import PhaseTwo.ManuscriptSteinbergFactor

/-! # Unit leading coefficient from the rank-one Gauss identity -/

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
variable (d : F.Data) (V : Highest F)

def IsTop : Prop :=
  ∀ j, j ≠ V.top → d.height (V.wt j) < d.height (V.wt V.top)

variable {d V}

theorem IsTop.unique (h : V.IsTop d) {j : V.I} (he : V.wt j = V.wt V.top) :
    j = V.top := by
  by_contra hj
  exact (h j hj).ne (congrArg d.height he)

variable [Infinite K]

theorem IsTop.fixed (h : V.IsTop d) (D : System d) (k : Fin F.rank) (z : K)
    (j : V.I) (hj : j ≠ V.top) : V.mat ((D.pin k).plus.u z) j V.top = 0 := by
  by_contra he
  have hn : V.mat ((D.pin k).plus.u z * 1) j V.top ≠ 0 := by rwa [mul_one]
  obtain ⟨m,hm⟩ := V.exists_weight _ Implements.one _ _ z hn
  change V.wt j = V.wt V.top + (m : ℤ) • D.α k at hm
  have hl := h j hj
  rw [hm,d.height_add] at hl
  have hs : 0 ≤ d.height ((m : ℤ) • D.α k) := by
    rw [height,Lattice.smul_pair]
    exact mul_nonneg (Int.natCast_nonneg m) (D.positive k).le
  omega

theorem IsTop.leading (h : V.IsTop d) (D : System d) (k : Fin F.rank) :
    V.mat (D.factor k 1) V.top V.top = 1 := by
  have hp := D.positive k
  have hn : d.height (-D.α k) ≠ 0 := by
    rw [height,Lattice.neg_pair,neg_ne_zero]
    exact hp.ne'
  have he := V.diag_root (D.pin k).minus hn V.top 1
  rw [(D.pin k).one, map_mul, Matrix.mul_apply, Finset.sum_eq_single V.top] at he
  · rwa [V.diag_root _ hp.ne',mul_one] at he
  · intro j _ hj
    rw [h.fixed D k 1 j hj,mul_zero]
  · exact fun hx => (hx (Finset.mem_univ _)).elim

end Highest

theorem Family.top (V : Family D) (i : Fin F.rank) : (V.rep i).IsTop d := by
  intro j hj
  rw [V.highest]
  exact V.lower i j hj

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
