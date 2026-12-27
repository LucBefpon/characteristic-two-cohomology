import PhaseTwo.ManuscriptTableGWeightDirections

/-!
# The three missing short-root directions

The negative highest short root is obtained by moving a toral tangent.
For the two other negative short roots, the rank-one Gauss identity
moves a positive long-root direction to the required adjoint curve.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

namespace SemisimpleClass

variable {p : d.RootGroups} {z : Kˣ} {a : F.P} {x : G.lie}

variable (r : d.Root (rt ht 2 1))

theorem torus_move (red : G.Reductive) (b : d.Root (ht.simple 0)) (z : Kˣ) :
    r.minus.vector ∈ space F (r.minus.u 1) (toral ht z) := by
  have hx := diagonal b.coroot_mem F.torus_plus
  have hz := diagonal b.coroot_mem (diagonal_central (torus ht z))
  have hv : ∀ n : ℕ, 2 ≤ n →
      r.minus.term b.corootTangent n ∈ space F (r.minus.u 1) (toral ht z) := by
    intro n hn
    have h := r.minus.term_weight (F.T.tangent_weight_zero b.coroot_mem) n
    rw [zero_add,smul_neg,times,neg] at h
    have he : r.minus.term b.corootTangent n = 0 := by
      by_contra he
      have hu := support ht red (by omega) h he
      unfold Positive at hu
      omega
    rw [he]
    exact Submodule.zero_mem _
  have hh := first_term r.minus (borel hx) (shifted hz) hv
  rw [b.coroot_action r.minus.vector_weight,neg_pair,pair₀,
    show -(2 * 2 - 3 * 1 : ℤ) = -1 by decide,Int.cast_neg,Int.cast_one,neg_one_smul] at hh
  exact (Submodule.neg_mem_iff _).mp hh

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem gauss : r.minus.u 1 = r.plus.u 1 * r.n * r.plus.u 1 := by
  have e : cocharacter (d.coroot (rt ht 2 1)) (1 : Kˣ) = 1 := by
    funext i
    exact one_zpow _
  simpa only [e,map_one,inv_one,Units.val_one,mul_one] using r.gauss 1

theorem long_move (red : G.Reductive) (h : p.RootSpaces) (h₃ : z^3 = 1)
    {j : ℤ} (hj : j = -1 ∨ j = -2) (hx : F.T.Weight (rt ht (-3) j) x) :
    localAd (r.plus.u 1) x ∈ space F (r.minus.u 1) (toral ht z) := by
  have hy := r.implements.adjoint hx
  rw [short_action ht red,show -(-3:ℤ) = 3 by decide] at hy
  have ha : rt ht 3 (j - -3) ∈ d.signedRoots := by
    rw [signed ht red]
    unfold Positive
    omega
  have hm := fixed_direction h ha (fixed_long ht red h₃ (Or.inr (Or.inl rfl))) hy
  have hh := shifted (F := F) (u := r.minus.u 1) hm
  have hi : r.n*r.n = 1 := by nth_rw 1 [← r.inv]; exact inv_mul_cancel _
  have he : localAd (r.minus.u 1) (localAd r.n x) = localAd (r.plus.u 1) x := by
    rw [gauss ht r,localAd_mul,top_fixed ht red r.plus hy,localAd_mul,
      ← localAd_mul r.n r.n,hi,localAd_one]
  rw [he] at hh
  exact hh

theorem long_linear (red : G.Reductive) (h : p.RootSpaces) (h₃ : z^3 = 1)
    {j : ℤ} (hj : j = -1 ∨ j = -2) (hx : F.T.Weight (rt ht (-3) j) x) :
    G.model.ad x r.plus.vector ∈ space F (r.minus.u 1) (toral ht z) := by
  have ha : rt ht (-3) j ∈ d.signedRoots := by
    rw [signed ht red]
    unfold Positive
    omega
  refine first_term r.plus (bottom ht red h h₃ _ (Or.inl rfl) ha hx)
    (long_move ht r red h h₃ hj hx) ?_
  intro n hn
  have hv := r.plus.term_weight hx n
  rw [times,plus] at hv
  by_cases he : r.plus.term x n = 0
  · rw [he]
    exact Submodule.zero_mem _
  have hu := support ht red (by omega) hv he
  exact borel (upper h ((positive ht red _ _).mpr
    (by unfold Positive at hu ⊢; omega)) hv)

end SemisimpleClass
end PhaseTwo.ManuscriptTable.GTwo
