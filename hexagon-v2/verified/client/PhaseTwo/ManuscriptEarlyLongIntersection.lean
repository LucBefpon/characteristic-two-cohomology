import PhaseTwo.ManuscriptEarlyLongSolve
import PhaseTwo.ManuscriptEarlyLongAxes

/-! # The toral intersection in Lemma 5.2 -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

open CharTwo.Lattice

theorem Frame.two (i : r.I) : pair i.val (r.d.coroot i.val) = 2 :=
  (r.d.reflection _ (r.hc.sub i.property)).1

theorem Frame.orth {i j : r.I} (hne : i ≠ j) :
    pair i.val (r.d.coroot j.val) = 0 :=
  r.hc.orth _ i.property _ j.property (fun h => hne (Subtype.ext h))

theorem Frame.w_neg (i : r.I) : r.w i.val = -i.val := by
  classical
  have h := r.hc.expand i.val
  rw [← Finset.sum_attach r.C,Finset.sum_eq_single i] at h
  · rw [r.two,two_zsmul] at h
    exact neg_injective (by
      rw [neg_neg]
      exact add_left_cancel (show i.val + -r.w i.val = i.val + i.val from h))
  · intro j _ hj
    rw [r.orth (Ne.symm hj),zero_smul]
  · exact fun hh => (hh (Finset.mem_univ _)).elim

theorem Frame.even {u : r.I → ℤ} {z : r.F.P}
    (he : ∑ i, u i • i.val = z + z) :
    r.w z = -z ∧ ∀ i : r.I, pair z (r.d.coroot i.val) = u i := by
  classical
  constructor
  · have hz : r.w (z + z) = -(z + z) := by
      rw [← he,map_sum,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,r.w_neg,smul_neg]
    rw [map_add] at hz
    funext j
    have h := congrFun hz j
    simp only [Pi.add_apply,Pi.neg_apply] at h ⊢
    omega
  intro i
  have hi := congrArg (fun a => pair a (r.d.coroot i.val)) he
  rw [sum_pair,Finset.sum_eq_single i,add_pair] at hi
  · rw [smul_pair,r.two] at hi
    omega
  · intro j _ hj
    rw [smul_pair,r.orth hj,mul_zero]
  · exact fun hh => (hh (Finset.mem_univ _)).elim

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem Frame.coefficients (c : r.L) (h : r.H c ∈ r.V) : c ∈ r.Cmap.range := by
  let R : Matrix (Fin r.F.rank) r.I ℤ := Matrix.of (fun j i => i.val j)
  have hs : ∀ (u : r.I → ℤ) (z : r.F.P), R.mulVecLin u = z + z →
      ∑ i, (u i : K) * c i = 0 := by
    intro u z he
    have hu : ∑ i, u i • i.val = z + z := by
      rw [← he]
      funext j
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (zsmul_eq_mul _ _).trans (mul_comm _ _)
    obtain ⟨ha,hp⟩ := r.even hu
    have hz := r.anti_zero h (r.H_toral c) z ha
    rw [r.H_char] at hz
    rw [← hz]
    exact Finset.sum_congr rfl fun i _ => by rw [hp,mul_comm]
  obtain ⟨x,hx⟩ := solve R c hs
  exact ⟨x,funext fun i => (r.Cmap_apply x i).trans (hx i)⟩

theorem Frame.kernel_le : r.H.ker ≤ r.Cmap.range := by
  intro c hc
  apply r.coefficients
  rw [LinearMap.mem_ker.mp hc]
  exact Submodule.zero_mem _

theorem Frame.intersection : r.H.range ⊓ r.V = r.D := by
  apply le_antisymm
  · rintro _ ⟨⟨c,rfl⟩,h⟩
    obtain ⟨x,rfl⟩ := r.coefficients c h
    rw [r.D_eq]
    exact ⟨x,rfl⟩
  · refine le_inf ?_ r.D_le
    rw [r.D_eq]
    exact LinearMap.range_comp_le_range _ _

end
end PhaseTwo.Manuscript.Long
