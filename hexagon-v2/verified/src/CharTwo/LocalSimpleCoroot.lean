import CharTwo.LocalCorootCount

/-!
# The highest coroot in simple coordinates

Only the integral basis and the off-diagonal sign of simple pairings
are used. A positive semidefinite form on the cocharacter lattice sums
over all roots. Testing it on the negative part of the highest coroot
shows that every coefficient meeting a positive pairing is positive.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P} {I : Type}

def corootForm (d : F.Data) (y z : F.Y) := ∑ b ∈ d.roots,
  Lattice.pair b y * Lattice.pair b z

theorem corootForm_nonneg (d : F.Data) (y : F.Y) : 0 ≤ d.corootForm y y :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem corootForm_zero (d : F.Data) {y : F.Y} (h : d.corootForm y y ≤ 0)
    (ha : a ∈ d.roots) : Lattice.pair a y = 0 := by
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
    mul_self_nonneg (Lattice.pair b y))).mp (le_antisymm h (d.corootForm_nonneg y)) a ha
  exact mul_self_eq_zero.mp he

theorem Signed.corootForm_pair (s : d.Signed) (ha : a ∈ d.roots) (y : F.Y) :
    2 * d.corootForm (d.coroot a) y =
      d.corootForm (d.coroot a) (d.coroot a) * Lattice.pair a y := by
  have he := s.orient_sum ha (fun b => Lattice.pair b (d.coroot a) * Lattice.pair b y)
  have ht : d.corootForm (d.coroot a) y =
      d.corootForm (d.coroot a) (d.coroot a) * Lattice.pair a y -
      d.corootForm (d.coroot a) y := by
    refine he.symm.trans ?_
    rw [corootForm,corootForm,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    have hb : Lattice.pair (d.rootReflection a b) (d.coroot a) *
        Lattice.pair (d.rootReflection a b) y =
        Lattice.pair b (d.coroot a) * Lattice.pair b (d.coroot a) * Lattice.pair a y -
        Lattice.pair b (d.coroot a) * Lattice.pair b y := by
      rw [d.reflection_apply,sub_pair,sub_pair,smul_pair,smul_pair,(d.reflection _ ha).1]
      ring
    unfold orient
    split
    · exact hb
    rw [neg_pair,neg_pair,neg_mul_neg,hb]
  omega

theorem pair_zsmul (x : F.P) (n : ℤ) (y : F.Y) :
    Lattice.pair x (n • y) = n * Lattice.pair x y := by
  simp only [Lattice.pair,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Finset.mul_sum,mul_left_comm]

theorem corootForm_sum [Fintype I] (d : F.Data) (y : I → F.Y) (c : I → ℤ) (z : F.Y) :
    d.corootForm (∑ i, c i • y i) z = ∑ i, c i * d.corootForm (y i) z := by
  simp only [corootForm,pair_sum,pair_zsmul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

/-- An integral basis of simple coroots in the group's own lattice. -/
structure CorootBasis (d : F.Data) (I : Type) where
  simple : I → F.P
  mem : ∀ i, simple i ∈ d.roots
  basis : Module.Basis I ℤ F.Y
  basis_eq : ∀ i, basis i = d.coroot (simple i)
  offdiag : ∀ i j, i ≠ j → Lattice.pair (simple i) (basis j) ≤ 0

namespace CorootBasis
variable [Fintype I] (B : d.CorootBasis I)

def coeff (a : F.P) (i : I) := B.basis.repr (d.coroot a) i

def mult (a : F.P) (i : I) := Lattice.pair a (B.basis i)

def negative (a : F.P) := ∑ i, max (-(B.coeff a i)) 0 • B.basis i

theorem sum (a : F.P) : ∑ i, B.coeff a i • B.basis i = d.coroot a := B.basis.sum_repr _

theorem positive_part (a : F.P) :
    d.coroot a + B.negative a = ∑ i, max (B.coeff a i) 0 • B.basis i := by
  unfold negative
  nth_rw 1 [← B.sum a]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← add_smul,show B.coeff a i + max (-B.coeff a i) 0 =
    max (B.coeff a i) 0 by omega]

theorem partial_bound (i : I) (hi : B.coeff a i ≤ 0) :
    Lattice.pair (B.simple i) (d.coroot a) + Lattice.pair (B.simple i) (B.negative a) ≤ 0 := by
  rw [← pair_add,B.positive_part,pair_sum]
  apply Finset.sum_nonpos
  intro j _
  rw [pair_zsmul]
  by_cases he : i = j
  · rw [← he,max_eq_right hi,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (B.offdiag i j he)

theorem negative_orthogonal (s : d.Signed)
    (hne : ∀ b ∈ d.roots, 0 ≤ Lattice.pair b (d.coroot a)) (i : I) :
    Lattice.pair (B.simple i) (B.negative a) = 0 := by
  apply d.corootForm_zero _ (B.mem i)
  rw [show B.negative a = _ from rfl,negative,corootForm_sum]
  apply Finset.sum_nonpos
  intro j _
  by_cases hj : 0 ≤ B.coeff a j
  · rw [max_eq_right (by omega : -(B.coeff a j) ≤ 0),zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
  have hh := B.partial_bound j (le_of_not_ge hj)
  have hn := hne _ (B.mem j)
  have he := s.corootForm_pair (B.mem j) (B.negative a)
  have hl := mul_nonpos_of_nonneg_of_nonpos
    (d.corootForm_nonneg (d.coroot (B.simple j)))
    (show Lattice.pair (B.simple j) (B.negative a) ≤ 0 by omega)
  rw [← he] at hl
  rw [B.basis_eq]
  exact (show d.corootForm (d.coroot (B.simple j)) (B.negative a) ≤ 0 by omega)

variable [Infinite K]

theorem total_of_nonneg (s : d.Signed) (ha : a ∈ d.roots)
    (hne : ∀ b ∈ d.roots, 0 ≤ Lattice.pair b (d.coroot a)) :
    PairTotal (B.coeff a) (B.mult a) := by
  have hn (i : I) := hne _ (B.mem i)
  have he (i : I) : 0 < B.mult a i ↔ 0 < Lattice.pair (B.simple i) (d.coroot a) := by
    rw [mult,B.basis_eq,d.pair_positive_iff ha (B.mem i)]
  have hm (i : I) : 0 ≤ B.mult a i := by
    by_cases hi : Lattice.pair (B.simple i) (d.coroot a) = 0
    · rw [mult,B.basis_eq,(d.pair_zero_iff ha (B.mem i)).mpr hi]
    exact ((he i).mpr (lt_of_le_of_ne (hn i) (Ne.symm hi))).le
  refine ⟨hm,?_,?_⟩
  · intro i hi
    have hh := (he i).mp (lt_of_le_of_ne (hm i) (Ne.symm hi))
    by_contra! hc
    have ht := B.partial_bound i hc
    rw [B.negative_orthogonal s hne i] at ht
    omega
  · have hh := (d.reflection _ ha).1
    nth_rw 1 [← B.sum a] at hh
    simp only [pair_sum,pair_zsmul] at hh
    exact hh


theorem total (s : d.Signed) (ha : Highest d.roots a) : PairTotal (B.coeff a) (B.mult a) :=
  B.total_of_nonneg s ha.1 (s.highest_nonneg (Finset.Subset.refl _) ha)

end CorootBasis
end
end CharTwo.AffineGroup.Flag.Data
