import CharTwo.LocalDomain
import CharTwo.VertexGrading

/-!
# Polynomial jets at the origin

Powers of the ideal of the origin are characterized by the vanishing
of all lower homogeneous components. The degree-n term is therefore
the actual symbol of a polynomial of order at least n.
-/

namespace CharTwo.Local
noncomputable section
open MvPolynomial
open scoped Pointwise

variable {ι K : Type} [Field K]

abbrev Q (ι K : Type) [Field K] := MvPolynomial ι K

def origin (ι K : Type) [Field K] : Ideal (Q ι K) := RingHom.ker constantCoeff

theorem mem_origin {x : Q ι K} : x ∈ origin ι K ↔ x.coeff 0 = 0 := by
  rw [origin, RingHom.mem_ker, constantCoeff_eq]

theorem X_origin (i : ι) : (X i : Q ι K) ∈ origin ι K :=
  RingHom.mem_ker.mpr (constantCoeff_X K i)

theorem monomial_origin (a : ι →₀ ℕ) (r : K) :
    MvPolynomial.monomial a r ∈ origin ι K ^ Finsupp.degree a := by
  induction a using Finsupp.induction₂ with
  | zero => rw [map_zero, pow_zero, Ideal.one_eq_top]; trivial
  | add_single i s b _ _ ih =>
    clear * - i s b ih
    induction s with
    | zero => simpa only [Finsupp.single_zero, add_zero] using ih
    | succ n hn =>
      rw [Finsupp.single_add, ← add_assoc, map_add, Finsupp.degree_single, pow_succ]
      have he : MvPolynomial.monomial (b + Finsupp.single i n + Finsupp.single i 1) r =
          MvPolynomial.monomial (b + Finsupp.single i n) r * X i := by
        rw [X, monomial_mul_monomial, mul_one]
      rw [he]
      exact Ideal.mul_mem_mul hn (X_origin _)

theorem degree_of_mem_origin_pow {n : ℕ} {x : Q ι K} (hx : x ∈ origin ι K ^ n) :
    ∀ a ∈ x.support, n ≤ Finsupp.degree a := by
  classical
  induction n generalizing x with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ n ih =>
    rw [pow_succ, ← Ideal.smul_eq_mul] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro y hy z hz a ha
      obtain ⟨b, hb, c, hc, rfl⟩ :=
        Finset.mem_add.mp (MvPolynomial.support_mul y z ha)
      have hn := ih hy b hb
      have hc' : Finsupp.degree c ≠ 0 := by
        intro h
        obtain rfl := (Finsupp.degree_eq_zero_iff _).mp h
        exact mem_support_iff.mp hc (mem_origin.mp hz)
      rw [map_add]
      omega
    · intro y z hy hz a ha
      rcases Finset.mem_union.mp (support_add ha) with h | h
      · exact hy _ h
      · exact hz _ h

theorem mem_origin_pow {n : ℕ} {x : Q ι K} :
    x ∈ origin ι K ^ n ↔ ∀ a ∈ x.support, n ≤ Finsupp.degree a := by
  refine ⟨degree_of_mem_origin_pow, ?_⟩
  intro h
  rw [x.as_sum]
  exact sum_mem fun a ha => Ideal.pow_le_pow_right (h a ha) (monomial_origin a _)

theorem component_hom (n : ℕ) (x : Q ι K) : (homogeneousComponent n x).IsHomogeneous n :=
  (mem_homogeneousSubmodule _ _).mp (homogeneousComponent_mem _ _)

theorem hom_component {n : ℕ} {x : Q ι K} (hx : x.IsHomogeneous n) (k : ℕ) :
    homogeneousComponent k x = if k = n then x else 0 :=
  homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hx)

theorem hom_component_self {n : ℕ} {x : Q ι K} (hx : x.IsHomogeneous n) :
    homogeneousComponent n x = x := by rw [hom_component hx, ite_eq_left rfl]

theorem homogeneous_origin {n : ℕ} {x : Q ι K} (hx : x.IsHomogeneous n) :
    x ∈ origin ι K ^ n := by
  apply mem_origin_pow.mpr
  intro a ha
  exact (Int.natCast_inj.mp (Vertex.hom_nat.mpr hx (mem_support_iff.mp ha))).ge

theorem mem_origin_pow_iff {n : ℕ} {x : Q ι K} :
    x ∈ origin ι K ^ n ↔ ∀ k < n, homogeneousComponent k x = 0 := by
  rw [mem_origin_pow]
  constructor
  · intro h k hk
    apply MvPolynomial.ext
    intro a
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split
    · next he =>
      by_contra hn
      have := h a (mem_support_iff.mpr hn)
      omega
    · rfl
  · intro h a ha
    by_contra! hn
    have he := congrArg (fun p : Q ι K => p.coeff a) (h _ hn)
    change (homogeneousComponent _ x).coeff a = 0 at he
    rw [coeff_homogeneousComponent, ite_eq_left rfl] at he
    exact mem_support_iff.mp ha he

theorem high_component {n : ℕ} {x : Q ι K} (hx : x ∈ origin ι K ^ (n+1)) :
    homogeneousComponent n x = 0 :=
  mem_origin_pow_iff.mp hx n (Nat.lt_succ_self _)

theorem high_homogeneous {n : ℕ} {x : Q ι K} (hx : x.IsHomogeneous n)
    (hh : x ∈ origin ι K ^ (n+1)) : x = 0 :=
  (hom_component_self hx).symm.trans (high_component hh)

theorem remainder {n : ℕ} {x : Q ι K} (hx : x ∈ origin ι K ^ n) :
    x - homogeneousComponent n x ∈ origin ι K ^ (n+1) := by
  apply mem_origin_pow_iff.mpr
  intro k hk
  rw [map_sub, hom_component (component_hom n x)]
  by_cases h : k = n
  · subst k; rw [ite_eq_left rfl, sub_self]
  · rw [ite_eq_right h, mem_origin_pow_iff.mp hx _ (by omega), sub_zero]

theorem leading_mul {n k : ℕ} {x y : Q ι K} (hx : x ∈ origin ι K ^ n)
    (hy : y ∈ origin ι K ^ k) :
    homogeneousComponent (n+k) (x*y) = homogeneousComponent n x * homogeneousComponent k y := by
  let a := homogeneousComponent n x
  let b := homogeneousComponent k y
  have he : x*y - a*b ∈ origin ι K ^ (n+k+1) := by
    rw [show x*y - a*b = (x-a)*y + a*(y-b) by rw [sub_mul, mul_sub, sub_add_sub_cancel]]
    apply Submodule.add_mem
    · rw [Nat.add_right_comm]
      exact Symbol.mul_pow_mem (remainder hx) hy
    · rw [Nat.add_assoc]
      exact Symbol.mul_pow_mem (homogeneous_origin (component_hom n x)) (remainder hy)
  have hh := high_component he
  dsimp only [a, b] at hh
  rw [map_sub, hom_component_self ((component_hom n x).mul (component_hom k y))] at hh
  exact sub_eq_zero.mp hh

end
end CharTwo.Local
