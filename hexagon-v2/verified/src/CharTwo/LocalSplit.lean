import CharTwo.LocalJets
import Frontier.LiftComplete

/-!
# A polynomial differential with its linear and quadratic parts

The chart is centered at a zero of the vector field. The two derivations
are specified by the degrees of their values on the variables. Their
squares and commutator vanish by homogeneous projection, even when the
field is finite.
-/
namespace CharTwo.Local
noncomputable section
open MvPolynomial

variable {ι K : Type} [Field K]

abbrev Der (ι K : Type) [Field K] := Derivation K (Q ι K) (Q ι K)

theorem derivation_homogeneous (D : Der ι K) (k : ℕ)
    (h : ∀ i, (D (X i)).IsHomogeneous (1+k)) {n : ℕ} {x : Q ι K}
    (hx : x.IsHomogeneous n) : (D x).IsHomogeneous (n+k) := by
  have hmono (a : ι →₀ ℕ) (r : K) :
      (D (monomial a r)).IsHomogeneous (Finsupp.degree a + k) := by
    induction a using Finsupp.induction₂ with
    | zero =>
      rw [monomial_zero', C_eq_algebraMap, Derivation.map_algebraMap]
      exact isHomogeneous_zero _ _ _
    | add_single i s b _ _ ih =>
      clear * - h i s b ih
      induction s with
      | zero => simpa only [Finsupp.single_zero, add_zero] using ih
      | succ n hn =>
        let a := b + Finsupp.single i n
        have he : monomial (b + Finsupp.single i (n+1)) r = monomial a r * X i := by
          rw [X, monomial_mul_monomial, mul_one, Finsupp.single_add, ← add_assoc]
        rw [he, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Finsupp.single_add, ← add_assoc,
          map_add, Finsupp.degree_single]
        apply IsHomogeneous.add
        · rw [Nat.add_assoc]
          exact (isHomogeneous_monomial r (d := a) rfl).mul (h i)
        · rw [mul_comm, Nat.add_right_comm]
          exact hn.mul (isHomogeneous_X _ _)
  rw [x.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro a ha
  have he : Finsupp.degree a = n := Int.natCast_inj.mp (Vertex.hom_nat.mpr hx (mem_support_iff.mp ha))
  rw [← he]
  exact hmono _ _

/-- The local split of a vector field at a zero. -/
structure Split (ι K : Type) [Field K] where
  d₀ : Der ι K
  d₁ : Der ι K
  linear : ∀ i, (d₀ (X i)).IsHomogeneous 1
  quadratic : ∀ i, (d₁ (X i)).IsHomogeneous 2
  square : ∀ x, (d₀ + d₁) ((d₀ + d₁) x) = 0

namespace Split
variable (P : Split ι K)

def D : Differential K (Q ι K) := ⟨P.d₀ + P.d₁, P.square⟩

theorem formula (x : Q ι K) : P.D.d x = P.d₀ x + P.d₁ x := rfl

theorem hom₀ {n : ℕ} {x : Q ι K} (h : x.IsHomogeneous n) : (P.d₀ x).IsHomogeneous n :=
  derivation_homogeneous P.d₀ 0 P.linear h

theorem hom₁ {n : ℕ} {x : Q ι K} (h : x.IsHomogeneous n) : (P.d₁ x).IsHomogeneous (n+1) :=
  derivation_homogeneous P.d₁ 1 P.quadratic h

theorem component₀ (n : ℕ) (x : Q ι K) :
    P.d₀ (homogeneousComponent n x) = homogeneousComponent n (P.d₀ x) := by
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | monomial a r =>
    have hx := isHomogeneous_monomial (d := a) r rfl
    rw [hom_component hx, hom_component (P.hom₀ hx)]
    split <;> simp

theorem component₁ (n : ℕ) (x : Q ι K) :
    P.d₁ (homogeneousComponent n x) = homogeneousComponent (n+1) (P.d₁ x) := by
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | monomial a r =>
    have hx := isHomogeneous_monomial (d := a) r rfl
    rw [hom_component hx, hom_component (P.hom₁ hx)]
    simp only [Nat.add_right_cancel_iff]
    split <;> simp

theorem component₁_zero (x : Q ι K) : homogeneousComponent 0 (P.d₁ x) = 0 := by
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]
  | monomial a r =>
    have hx := isHomogeneous_monomial (d := a) r rfl
    rw [hom_component (P.hom₁ hx), ite_eq_right (Nat.zero_ne_add_one _)]

theorem split_square (x : Q ι K) :
    P.d₀ (P.d₀ x) = 0 ∧ P.d₁ (P.d₁ x) = 0 ∧
      P.d₀ (P.d₁ x) + P.d₁ (P.d₀ x) = 0 := by
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy =>
    simp only [map_add, hx.1, hy.1, hx.2.1, hy.2.1, zero_add, true_and]
    rw [add_add_add_comm, hx.2.2, hy.2.2, zero_add]
  | monomial a r =>
    let x := monomial a r
    let n := Finsupp.degree a
    have hx : x.IsHomogeneous n := isHomogeneous_monomial r rfl
    have he := P.D.sq x
    rw [P.formula, P.formula, map_add, map_add, add_assoc, ← add_assoc (P.d₀ (P.d₁ x))] at he
    have hu := P.hom₀ (P.hom₀ hx)
    have hv := (P.hom₀ (P.hom₁ hx)).add (P.hom₁ (P.hom₀ hx))
    have hw := P.hom₁ (P.hom₁ hx)
    have h₀ := congrArg (homogeneousComponent n) he
    rw [map_add, map_add, map_zero, hom_component_self hu,
      hom_component hv, hom_component hw, ite_eq_right (by omega : n ≠ n+1),
      ite_eq_right (by omega : n ≠ n+1+1), add_zero, add_zero] at h₀
    have h₁ := congrArg (homogeneousComponent (n+1+1)) he
    rw [map_add, map_add, map_zero, hom_component_self hw, hom_component hu,
      hom_component hv, ite_eq_right (by omega : n+1+1 ≠ n),
      ite_eq_right (by omega : n+1+1 ≠ n+1), zero_add, zero_add] at h₁
    rw [h₀, h₁, zero_add, add_zero] at he
    exact ⟨h₀, h₁, he⟩

theorem square₀ (x : Q ι K) : P.d₀ (P.d₀ x) = 0 := (P.split_square x).1

theorem square₁ (x : Q ι K) : P.d₁ (P.d₁ x) = 0 := (P.split_square x).2.1

theorem commute [CharP K 2] (x : Q ι K) : P.d₀ (P.d₁ x) = P.d₁ (P.d₀ x) :=
  add_right_cancel ((P.split_square x).2.2.trans (twice K _).symm)

def first : Differential K (Q ι K) := ⟨P.d₀, P.square₀⟩
def second : Differential K (Q ι K) := ⟨P.d₁, P.square₁⟩

end Split
end
end CharTwo.Local
