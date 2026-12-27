import PhaseTwo.ManuscriptVolumeRootScale
import PhaseTwo.OrbitFieldChainBase

/-!
# Polynomial interpolation of regular functions from their squares
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open Polynomial CharTwo.ExtensionA204.FaceAndDoubleRees
variable [CharP K 2] [IsDomain A]

omit [IsDomain A] [CharP K 2] in
theorem square_coeff {N : ℕ} {w : ℕ → A}
    (h : ∀ c : Kˣ, (∑ i ∈ Finset.range N, (c:K)^i • w i) ∈ squares K A) :
    ∀ i < N, w i ∈ squares K A := by
  let U := (squares K A).toSubmodule
  have hh (c : Kˣ) : (∑ i ∈ Finset.range N, (c:K)^i • U.mkQ (w i)) = 0 := by
    simp_rw [← map_smul,← map_sum]
    exact (Submodule.Quotient.mk_eq_zero U).mpr (h c)
  exact fun i hi => (Submodule.Quotient.mk_eq_zero U).mp
    (coeff_eq_zero_of_sum_units_smul_eq_zero N (fun i => U.mkQ (w i)) hh _ hi)

theorem square_interpolate {N : ℕ} (hn : 0 < N) (w : ℕ → A) {f : Kˣ → A}
    (h : ∀ c : Kˣ, (f c)^2 = ∑ i ∈ Finset.range N, (c:K)^i • w i)
    (h₀ : ∃ k : K, w 0 = algebraMap K A k) :
    ∃ p : Polynomial A, (∀ c : Kˣ, p.eval (algebraMap K A c.val) = f (c^2)) ∧
      ∃ k : K, p.eval 0 = algebraMap K A k := by
  have hs := square_coeff (K := K) (w := w) (N := N)
    (fun c => by rw [← h c]; exact sq_mem K _)
  have he (i : ℕ) : ∃ v, i < N → v^2 = w i := by
    by_cases hi : i < N
    · obtain ⟨v,hv⟩ := (mem_squares_iff _).mp (hs i hi)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h' => (hi h').elim⟩
  choose v hv using he
  let _ := CharP.of_ringHom_of_ne_zero (algebraMap K A) 2 (by decide)
  refine ⟨∑ i ∈ Finset.range N, Polynomial.C (v i) * Polynomial.X ^ i,?_,?_⟩
  · intro c
    apply frobenius_inj A 2
    rw [frobenius_def,frobenius_def,eval_finsetSum,OrbitFieldChain.sum_sq K,h]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_mul,eval_C,eval_pow,eval_X,mul_pow,hv i (Finset.mem_range.mp hi),
      pow_right_comm,Units.val_pow_eq_pow_val,Algebra.smul_def,map_pow,map_pow,mul_comm]
  obtain ⟨k,hk⟩ := h₀
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
  refine ⟨z,?_⟩
  rw [eval_finsetSum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn),
    eval_mul,eval_C,pow_zero,eval_one,mul_one]
  · apply frobenius_inj A 2
    rw [frobenius_def,frobenius_def,hv 0 hn,hk,← map_pow,hz]
  intro i _ hi
  rw [eval_mul,eval_pow,eval_X,zero_pow hi,mul_zero]

omit [CharP K 2] in
theorem poly_ext {p q : Polynomial A}
    (h : ∀ c : Kˣ, p.eval (algebraMap K A c.val) = q.eval (algebraMap K A c.val)) : p = q := by
  have hi : Set.Infinite {x : K | x ≠ 0} := by
    have e : {x : K | x ≠ 0} = Set.univ \ {0} := by ext; simp
    rw [e]
    exact (Set.infinite_univ (α := K)).sdiff (Set.finite_singleton _)
  apply eq_of_infinite_eval_eq
  apply (hi.image (FaithfulSMul.algebraMap_injective K A).injOn).mono
  rintro _ ⟨c,hc,rfl⟩
  exact h (Units.mk0 c hc)

end
end PhaseTwo.ManuscriptVolume
