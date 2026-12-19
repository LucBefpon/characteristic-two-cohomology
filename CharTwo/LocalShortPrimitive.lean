import CharTwo.LocalShortLift

/-!
# Indivisibility at two by descent in the coroot lattice

A nonzero cocharacter pairing by at most three in absolute value with
every root cannot be twice another cocharacter. If every evaluation
vanished in the field, all its integral coordinates in the coroot basis
would avoid ±1. Reflection in a suitable basis root would strictly
decrease their total absolute value, while preserving the hypotheses.
-/

namespace CharTwo.AffineGroup.Flag.Data.CorootBasis
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {I : Type} [Fintype I]
    (B : d.CorootBasis I) (s : d.Signed)

def size (y : F.Y) := ∑ i, (B.basis.repr y i).natAbs

def reflect (i : I) (y : F.Y) := y - Lattice.pair (B.simple i) y • B.basis i

omit [Fintype I] in
theorem pair_reflect (i : I) (x : F.P) (y : F.Y) :
    Lattice.pair x (B.reflect i y) = Lattice.pair (d.rootReflection (B.simple i) x) y := by
  change onCochar x (y - _ • B.basis i) = _
  rw [map_sub]
  change Lattice.pair x y - Lattice.pair x (_ • B.basis i) = _
  rw [pair_zsmul,B.basis_eq,reflection_apply,sub_pair,smul_pair,mul_comm]

theorem shrink (i : I) (y : F.Y)
    (hp : 0 < B.basis.repr y i * Lattice.pair (B.simple i) y)
    (hb : -3 ≤ Lattice.pair (B.simple i) y ∧ Lattice.pair (B.simple i) y ≤ 3)
    (he : ∀ x : F.P, (Lattice.pair x y : K) = 0) :
    B.size (B.reflect i y) < B.size y := by
  classical
  have hz := he (dualChar B.basis i)
  rw [dualChar_pair] at hz
  have h₁ : B.basis.repr y i ≠ 1 := fun e => one_ne_zero (by rw [e,Int.cast_one] at hz;exact hz)
  have h₂ : B.basis.repr y i ≠ -1 := fun e => one_ne_zero (by
    rw [e,Int.cast_neg,Int.cast_one,neg_eq_zero] at hz;exact hz)
  have ht : (B.basis.repr (B.reflect i y) i).natAbs < (B.basis.repr y i).natAbs := by
    rw [reflect,map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,
      Module.Basis.repr_self_apply,ite_eq_left rfl,smul_eq_mul,mul_one]
    rcases mul_pos_iff.mp hp with ⟨_,_⟩|⟨_,_⟩ <;> omega
  apply Finset.sum_lt_sum _ ⟨i,Finset.mem_univ i,ht⟩
  intro j _
  by_cases e : i = j
  · subst j
    exact ht.le
  rw [reflect,map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,
    Module.Basis.repr_self_apply,ite_eq_right e,smul_zero,sub_zero]

include B s in
theorem positive_coord (y : F.Y) (hy : 0 < d.corootForm y y) :
    ∃ i, 0 < B.basis.repr y i * Lattice.pair (B.simple i) y := by
  by_contra! h
  apply not_le.mpr hy
  nth_rw 1 [← B.basis.sum_repr y]
  rw [corootForm_sum]
  apply Finset.sum_nonpos
  intro i _
  rw [B.basis_eq]
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (d.corootForm_nonneg (d.coroot (B.simple i))) (h i)
  rw [mul_left_comm,← s.corootForm_pair (B.mem i),mul_left_comm] at hn
  omega

include B s in
theorem indivisible (y : F.Y) (hy : 0 < d.corootForm y y)
    (hb : ∀ b ∈ d.roots, -3 ≤ Lattice.pair b y ∧ Lattice.pair b y ≤ 3) :
    ¬ ∀ x : F.P, (Lattice.pair x y : K) = 0 := by
  induction y using WellFounded.induction (measure B.size).wf with
  | h y ih =>
    intro he
    obtain ⟨i,hi⟩ := B.positive_coord s y hy
    apply ih _ (B.shrink i y hi (hb _ (B.mem i)) he)
    · by_contra! hn
      have ht := d.corootForm_zero hn (B.mem i)
      rw [B.pair_reflect,d.reflection_neg _ (B.mem i),neg_pair,neg_eq_zero] at ht
      rw [ht,mul_zero] at hi
      exact lt_irrefl _ hi
    · intro b h'
      rw [B.pair_reflect]
      rcases s _ (B.mem i) _ h' with h₁|h₂
      · exact hb _ h₁
      have hh := hb _ h₂
      rw [neg_pair] at hh
      omega
    intro x
    rw [B.pair_reflect]
    exact he _

variable [Infinite K] [CharP K 2] {a : F.P}

include B in
theorem dominant_nonzero (g : d.DominantRoot a) (r : d.Root a) : r.corootTangent ≠ 0 := by
  have hy : 0 < d.corootForm (d.coroot a) (d.coroot a) := by
    by_contra! hn
    have ht := d.corootForm_zero hn g.root
    rw [g.two] at ht
    contradiction
  obtain ⟨x,hx⟩ := not_forall.mp (B.indivisible g.support.signed _ hy
    (fun b hb => ⟨by have := g.nonneg hb;omega,g.three hb⟩))
  exact r.coroot_ne hx

end
end CharTwo.AffineGroup.Flag.Data.CorootBasis
