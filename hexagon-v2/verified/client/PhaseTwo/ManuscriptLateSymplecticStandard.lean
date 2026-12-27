import PhaseTwo.ManuscriptLateSymplectic
import PhaseTwo.ManuscriptLateReduced
import PhaseTwo.ManuscriptLateReducedSp2
import ExtensionA204.ConcreteExamples

/-! # Theorem 12.6 for the standard symplectic form

Here the form is the interleaved matrix of Proposition 12.1. The rank-one
comparison uses the actual unreduced inversion equations of SL₂.
-/

namespace PhaseTwo.ManuscriptLate.Symplectic
noncomputable section
open CharTwo CharTwo.AffineGroup.Representation CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 950000

variable (K : Type) [Field K]

theorem standard_transpose (n : ℕ) : (sympJ K n).transpose = sympJ K n := by
  ext i j
  simp only [Matrix.transpose_apply,sympJ,blockAlt,Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem standard_square (n : ℕ) : sympJ K n * sympJ K n = 1 := by
  ext i k
  let j : Fin (2*n) := ⟨2 * (i.val / 2) + 1 - i.val % 2,by omega⟩
  have hj : j.val / 2 = i.val / 2 ∧ j ≠ i := by
    simp only [j,ne_eq,Fin.ext_iff]
    omega
  rw [Matrix.mul_apply,Matrix.one_apply,Finset.sum_eq_single j]
  · simp only [sympJ,blockAlt,Matrix.of_apply]
    split_ifs <;> simp <;> omega
  · intro a _ ha
    have hh : ¬ (i.val / 2 = a.val / 2 ∧ i ≠ a) := by omega
    simp only [sympJ,blockAlt,Matrix.of_apply,ite_eq_right hh,zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem standard_form (n : ℕ) (R : Type) [CommRing R] [Algebra K R] :
    form (sympJ K n) R = sympJ R n := by
  ext i j
  simp only [form,sympJ,blockAlt,Matrix.map_apply,Matrix.of_apply]
  split <;> simp

private theorem reduced_equiv {P Q : Type} [CommRing P] [CommRing Q] [Algebra K P] [Algebra K Q]
    (e : P ≃ₐ[K] Q) : IsReduced P ↔ IsReduced Q := by
  constructor
  · intro h
    constructor
    intro x hx
    apply e.symm.injective
    rw [map_zero]
    exact IsNilpotent.eq_zero (hx.map e.symm)
  · intro h
    constructor
    intro x hx
    apply e.injective
    rw [map_zero]
    exact IsNilpotent.eq_zero (hx.map e)

variable [CharP K 2]

theorem standard_reduced_iff (n : ℕ) :
    (IsReduced (MatPoly (Fin (2*n)) K ⧸ lieIdeal (sympJ K n)) ↔
      IsReduced (MatPoly (Fin (2*n)) K ⧸ symmetricIdeal (sympJ K n))) ∧
    (IsReduced (MatPoly (Fin (2*n)) K ⧸ groupIdeal (sympJ K n)) ↔
      IsReduced (MatPoly (Fin (2*n)) K ⧸ symmetricIdeal (sympJ K n))) :=
  ⟨reduced_equiv K (lieSymmetric _ (standard_transpose K n) (standard_square K n)),
    reduced_equiv K (groupSymmetric _ (standard_transpose K n) (standard_square K n))⟩

theorem rank_one_form {R : Type} [CommRing R] [Algebra K R] (g : Matrix (Fin 2) (Fin 2) R) :
    g.transpose * form (sympJ K 1) R * g = form (sympJ K 1) R ↔ g.det = 1 := by
  let j : Matrix (Fin 2) (Fin 2) R := !![0,1;-1,0]
  have hj : form (sympJ K 1) R = j := by
    rw [standard_form]
    have hn : -(1:R) = 1 := neg_eq_of_add_eq_zero_left (twice K _)
    ext i l
    fin_cases i <;> fin_cases l <;> simp [j,sympJ,blockAlt,hn]
  have he : g.transpose * j * g = g.det • j := by
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [j,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two] <;> ring
  rw [hj,he]
  constructor
  · intro h
    have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m 0 1) h
    simpa [j] using hh
  intro h
  rw [h,one_smul]

theorem rank_one_ideal :
    groupIdeal (sympJ K 1) =
      Ideal.comap (SL2.quotient K) (Inversion.equations (SL2.group K).σ) := by
  let q := Ideal.Quotient.mkₐ K (groupIdeal (sympJ K 1))
  apply le_antisymm
  · let p := SpTwo.π K
    let g : (SL2.group K).Point (SpTwo.B K) := ⟨p⟩
    have hg : g^2 = 1 :=
      (raw_group_test g).mp (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hh := congrArg (SL2.points K _) hg
    rw [map_pow,map_one,pow_two] at hh
    have hs : groupIdeal (sympJ K 1) ≤ RingHom.ker (p.comp (SL2.quotient K)) := by
      rw [group_test,rank_one_form K]
      exact ⟨(SL2.points K _ g).prop,congrArg Subtype.val hh⟩
    intro a ha
    rw [Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hs ha)
  · have hq : groupIdeal (sympJ K 1) ≤ RingHom.ker q :=
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [group_test,rank_one_form K] at hq
    let R := MatPoly (Fin 2) K ⧸ groupIdeal (sympJ K 1)
    let m : SL2.Mat R := ⟨value q,hq.1⟩
    let y := (SL2.points K R).symm m
    have he : SL2.points K R y = m := (SL2.points K R).apply_symm_apply _
    have hy : y^2 = 1 := by
      apply (SL2.points K R).injective
      rw [map_pow,map_one,he,pow_two]
      exact Subtype.ext hq.2
    have hc : y.eval.comp (SL2.quotient K) = q := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i,j⟩
      exact congrArg (fun x : SL2.Mat R => x i j) he
    intro a ha
    have hz : y.eval.comp (SL2.quotient K) a = 0 := (raw_group_test y).mpr hy ha
    rw [hc] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz

theorem rank_one_reduced :
    IsReduced (MatPoly (Fin 2) K ⧸ lieIdeal (sympJ K 1)) ∧
    IsReduced (MatPoly (Fin 2) K ⧸ groupIdeal (sympJ K 1)) := by
  have hg : IsReduced (MatPoly (Fin 2) K ⧸ groupIdeal (sympJ K 1)) := by
    let := SpTwo.group_reduced K
    constructor
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rintro ⟨n,hn⟩
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,rank_one_ideal,Ideal.mem_comap,map_pow] at hn
    rw [Ideal.Quotient.eq_zero_iff_mem,rank_one_ideal,Ideal.mem_comap]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact IsNilpotent.eq_zero ⟨n,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
  exact ⟨(reduced_equiv K (groupLie (sympJ K 1))).mp hg,hg⟩

end
end PhaseTwo.ManuscriptLate.Symplectic
