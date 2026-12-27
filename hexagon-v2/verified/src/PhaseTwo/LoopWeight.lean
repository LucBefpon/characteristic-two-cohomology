import PhaseTwo.ACSubdiagram
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Scaled fundamental weights over the original character lattice

The integral Cartan matrix has trivial kernel. Multiplying its adjugate
by its determinant produces all fundamental weights at the same positive
scale, regardless of saturation.
-/
namespace PhaseTwo.Loop
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Splitting CharTwo.PhaseTwo.AC
open CharTwo.AstraSprint.Levi CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

def matrix (d : F.Data) : Matrix (Node d) (Node d) ℤ := Matrix.of (cartan d)

theorem nonsingular (hs : d.RootSupport) : (matrix d).det ≠ 0 := by
  intro hz
  obtain ⟨u,hu,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hu
  exact funext (cartan_nondegenerate hs (u := u) fun i _ => by
    have he := congrFun h i
    rw [pair_coSum]
    change ∑ j, matrix d i j * u j = 0 at he
    rw [← he]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _)

theorem fundamental (hs : d.RootSupport) (i : Node d) :
    ∃ (n : ℕ) (a : F.P), 0 < n ∧ ∀ j : Node d,
      Lattice.pair a (d.coroot j.val) = if i = j then (n : ℤ) else 0 := by
  let M := matrix d
  have hp : 0 < M.det ^ 2 := sq_pos_of_ne_zero (nonsingular hs)
  let a := M.det • ∑ k, M.adjugate i k • k.val
  refine ⟨(M.det^2).toNat,a,by omega,?_⟩
  intro j
  rw [Int.toNat_of_nonneg hp.le]
  unfold a
  rw [smul_pair,sum_pair]
  have hm := congrArg (fun T : Matrix (Node d) (Node d) ℤ => T i j) M.adjugate_mul
  change (M.adjugate * M) i j = (M.det • (1 : Matrix (Node d) (Node d) ℤ)) i j at hm
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at hm
  simp only [smul_pair]
  change M.det * (∑ k, M.adjugate i k * M k j) = _
  rw [hm]
  split <;> ring

theorem anti_half (hs : d.RootSupport) (hd : d.NoDouble) (hex : d.Expansion)
    (w : d.Representative) (h : ¬ SimpleSaturated d) :
    ∃ (y : F.Y) (v : Node d → ℤ) (i : Node d), dualW0 d y = -y ∧
      coSum d v = (2:ℤ) • y ∧ v i = 1 := by
  unfold SimpleSaturated at h
  push Not at h
  obtain ⟨u,t,hu,i,hi⟩ := h
  let o := hs.opposes hex
  let p := opp o w.involutive
  obtain ⟨q,hq⟩ := cascade_coSum hs hd (sub_dual_cascade hex t)
  have hp : u + u ∘ p = (2 : ℤ) • q := by
    apply coSum_injective hs
    rw [coSum_add,coSum_smul,hq,smul_sub,← map_zsmul,← hu,dual_coSum o w,sub_neg_eq_add]
  let v : Node d → ℤ := fun j => u j % 2
  let z : Node d → ℤ := fun j => u j / 2
  have hv : v ∘ p = v := by
    funext j
    have h := congrFun hp j
    change u j + u (p j) = 2 * q j at h
    change u (p j) % 2 = u j % 2
    omega
  have he : u = v + (2:ℤ) • z := by
    funext j
    change u j = u j % 2 + 2 * (u j / 2)
    omega
  have hv' : coSum d v = (2:ℤ) • (t - coSum d z) := by
    rw [smul_sub,← hu,he,coSum_add,coSum_smul,add_sub_cancel_right]
  refine ⟨t - coSum d z,v,i,?_,hv',?_⟩
  · have hc : (2:ℤ) • dualW0 d (t-coSum d z) = (2:ℤ) • -(t-coSum d z) := by
      rw [← map_zsmul,smul_neg,← hv',dual_coSum o w,hv]
    funext j
    have hj := congrFun hc j
    simp only [Pi.smul_apply,smul_eq_mul] at hj
    omega
  change u i % 2 = 1
  obtain ⟨z,hz⟩ := hi
  omega

end
end PhaseTwo.Loop
