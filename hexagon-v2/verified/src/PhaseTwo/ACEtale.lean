import PhaseTwo.ACQuotient

/-!
# Finite étale diagonalizable kernels

Over an algebraically closed field a finite étale algebra is a product
of copies of the field. The character algebra of a finite abelian group
in characteristic two has this property precisely for odd order.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


/-- The split form of finite étaleness over an algebraically closed field. -/
def SplitFiniteEtale (k B : Type) [Field k] [CommRing B] [Algebra k B] : Prop :=
  ∃ I : Type, Finite I ∧ Nonempty (B ≃ₐ[k] (I → k))

variable {B : Type} [CommRing B] [Algebra K B]

omit [CharP K 2] in
theorem finiteEtale_of_reduced [Module.Finite K B] [IsReduced B] :
    SplitFiniteEtale K B := by
  let := IsArtinianRing.of_finite K B
  let e := (IsArtinianRing.equivPi B).restrictScalars K
  let f (m : MaximalSpectrum B) : (B ⧸ m.asIdeal) ≃ₐ[K] K := by
    let := Algebra.IsIntegral.of_finite K (B ⧸ m.asIdeal)
    exact (AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ m.asIdeal))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  exact ⟨MaximalSpectrum B,inferInstance,⟨e.trans (AlgEquiv.piCongrRight f)⟩⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem SplitFiniteEtale.reduced (h : SplitFiniteEtale K B) : IsReduced B := by
  obtain ⟨_,_,⟨e⟩⟩ := h
  exact isReduced_of_injective e e.injective

variable {Q : Type} [AddCommGroup Q]

theorem odd_double_injective (h : Odd (Nat.card Q)) :
    Function.Injective (fun x : Q => (2:ℕ) • x) := by
  intro x y he
  have hh : addOrderOf (x-y) ∣ 2 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_sub]
    exact sub_eq_zero.mpr he
  rcases (Nat.dvd_prime Nat.prime_two).mp hh with h'|h'
  · have he' := addOrderOf_nsmul_eq_zero (x-y)
    rw [h',one_smul] at he'
    exact sub_eq_zero.mp he'
  have := addOrderOf_dvd_natCard (x-y)
  rw [h'] at this
  rw [Nat.odd_iff] at h
  omega

omit [IsAlgClosed K] in
theorem square_coeff (h : Odd (Nat.card Q)) (x : AddMonoidAlgebra K Q) (i : Q) :
    (x^2).coeff ((2:ℕ) • i) = (x.coeff i) ^ 2 := by
  classical
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (AddMonoidAlgebra K Q)) 2 (by decide)
  induction x using AddMonoidAlgebra.induction_on with
  | of j =>
    rw [AddMonoidAlgebra.of_apply,show Multiplicative.toAdd (Multiplicative.ofAdd j) = j from rfl,
      AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single]
    by_cases he : i = j
    · subst i
      rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
    have hn : (2:ℕ) • i ≠ (2:ℕ) • j := fun hh => he (odd_double_injective h hh)
    rw [Finsupp.single_eq_of_ne hn,Finsupp.single_eq_of_ne he,zero_pow (by decide : 2 ≠ 0)]
  | add x y hx hy =>
    rw [add_pow_char,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,Finsupp.add_apply,hx,hy,add_pow_char]
  | smul r x hx =>
    rw [smul_pow,AddMonoidAlgebra.coeff_smul,AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply,Finsupp.smul_apply,hx,smul_eq_mul,smul_eq_mul,mul_pow]

omit [IsAlgClosed K] in
theorem reduced_diagonalizable (h : Odd (Nat.card Q)) : IsReduced (AddMonoidAlgebra K Q) := by
  rw [isReduced_iff_pow_one_lt 2 (by decide)]
  intro x hx
  apply AddMonoidAlgebra.ext
  ext i
  have hi := square_coeff h x i
  rw [hx,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hi
  rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  exact eq_zero_of_pow_eq_zero hi.symm

omit [IsAlgClosed K] in
theorem odd_of_reduced_diagonalizable [Finite Q] (h : IsReduced (AddMonoidAlgebra K Q)) :
    Odd (Nat.card Q) := by
  classical
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (AddMonoidAlgebra K Q)) 2 (by decide)
  let := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card]
  by_contra hn
  have he : 2 ∣ Fintype.card Q := by rw [Nat.odd_iff] at hn; omega
  obtain ⟨q,hq⟩ := exists_prime_addOrderOf_dvd_card 2 he
  have hq2 := addOrderOf_nsmul_eq_zero q
  rw [hq] at hq2
  have hnq : q ≠ 0 := by rintro rfl; simp at hq
  let x : AddMonoidAlgebra K Q := AddMonoidAlgebra.single q 1 - AddMonoidAlgebra.single 0 1
  have hx : x^2 = 0 := by
    rw [show x = _ from rfl,sub_pow_char,AddMonoidAlgebra.single_pow,AddMonoidAlgebra.single_pow,
      hq2,smul_zero,sub_self]
  have hx' := (isReduced_iff_pow_one_lt 2 (by decide)).mp h x hx
  unfold x at hx'
  have he' := congrArg (fun y : AddMonoidAlgebra K Q => y.coeff q) (sub_eq_zero.mp hx')
  simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hnq,
    one_ne_zero] at he'

theorem diagonalizable_etale_iff [Finite Q] :
    SplitFiniteEtale K (AddMonoidAlgebra K Q) ↔ Odd (Nat.card Q) := by
  refine ⟨fun h => odd_of_reduced_diagonalizable h.reduced,fun h => ?_⟩
  let := reduced_diagonalizable (K := K) h
  exact finiteEtale_of_reduced

/-- The central kernel corresponding to the full simply connected character lattice. -/
abbrev KernelAlgebra (d : F.Data) := AddMonoidAlgebra K (KernelChars d)

omit [Algebra.FiniteType K A] in
theorem kernel_etale_iff (hs : d.RootSupport) :
    SplitFiniteEtale K (KernelAlgebra d) ↔ SimpleSaturated d := by
  let := kernelChars_finite hs
  exact diagonalizable_etale_iff.trans (kernelChars_odd_iff hs)

end
end CharTwo.PhaseTwo.AC
