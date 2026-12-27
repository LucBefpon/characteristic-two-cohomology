import LeviCheck.PowerDenominator

/-!
# Frobenius powers of sections are products of translates up to span

This proves the power-surjectivity input in the isotypical argument
of Brion–Kumar, Proposition 4.2.12, in characteristic two. The proof
here uses a homogeneous recurrence and torus conjugation in place of
normalization of the two affine cones.
-/

namespace LeviCheck.Power

noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Highest CharTwo.Lattice CharTwo.Symbol Polynomial
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {μ : F.P}
  {x y r : A} {m n q : ℕ}

/-- A monic relation allows a fixed denominator to work for every power. -/
theorem clear_powers {d : ℕ} {c : ℕ → A} {z : A}
    (hc : ∀ i < d, c i ∈ piece G r (q*(d-i)))
    (he : x^d = ∑ i ∈ Finset.range d, c i * x^i)
    (hz : z ∈ piece G r m) (hx : z*x ∈ piece G r (m+q)) (n : ℕ) :
    z^d * x^n ∈ piece G r (m*d + q*n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n d with h|h
    · have ht := piece_mul (piece_pow hz (d-n)) (piece_pow hx n)
      rwa [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel h,add_mul,← add_assoc,
        ← Nat.left_distrib,Nat.sub_add_cancel h] at ht
    have hpow : x^n = x^d * x^(n-d) := by rw [← pow_add,Nat.add_sub_of_le h.le]
    rw [hpow,he,Finset.sum_mul,Finset.mul_sum]
    apply Submodule.sum_mem
    intro i hi
    have hu : i < d := Finset.mem_range.mp hi
    have hk := piece_mul (hc i hu) (ih (i+(n-d)) (by omega))
    rw [mul_assoc,← pow_add,mul_left_comm]
    rwa [add_left_comm,← Nat.left_distrib,show d-i+(i+(n-d)) = n by omega] at hk

variable [CharP K 2]

/-- Once a power of each translated generator clears all powers of a
section, one common Frobenius power of every positive-degree coefficient
does so. Additivity of Frobenius handles a linear combination of products. -/
theorem clear_coefficient {k N : ℕ} (hm : m ≤ 2^N)
    (hu : ∀ g, (G.regularL g r)^m * x ∈ piece G r (m+q))
    (hk : 0 < k) (hy : y ∈ piece G r k) :
    y^(2^N : ℕ) * x ∈ piece G r (k * 2^N + q) := by
  let := G.coordinate_char
  induction hy using Submodule.span_induction with
  | zero =>
    rw [zero_pow (Nat.two_pow_pos N).ne',zero_mul]
    exact Submodule.zero_mem _
  | add _ _ _ _ ha hb =>
    rw [add_pow_char_pow _ _ 2 N,add_mul]
    exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha =>
    rw [smul_pow,smul_mul_assoc]
    exact Submodule.smul_mem _ _ ha
  | mem _ hy =>
    obtain ⟨g,rfl⟩ := hy
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let a := G.regularL (g 0) r
    have hp : a^(2^N : ℕ) * x ∈ piece G r (2^N + q) := by
      have ht := piece_mul (piece_pow (piece_gen r (g 0)) (2^N-m)) (hu (g 0))
      rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel hm,one_mul,← add_assoc,
        Nat.sub_add_cancel hm] at ht
    have ht := piece_mul (piece_pow (piece_prod r (fun i : Fin k => g i.succ)) (2^N)) hp
    change (∏ i, G.regularL (g i) r)^(2^N : ℕ) * x ∈ _
    rw [Fin.prod_univ_succ,mul_pow,mul_comm _ ((∏ i : Fin k, G.regularL (g i.succ) r)^(2^N : ℕ)),
      mul_assoc,Nat.succ_mul,add_assoc]
    exact ht

/-- Eliminate a common denominator from an integral homogeneous element.
No bound on the dimension of the degree-zero algebra is needed. -/
theorem clear_integral (hq : 0 < q) (hi : IsIntegral (ray G r).algebra (C x * X^q))
    (hu : ∀ g, (G.regularL g r)^m * x ∈ piece G r (m+q)) :
    ∃ e : ℕ, x^(2^e : ℕ) ∈ piece G r (q * 2^e) := by
  let := G.coordinate_char
  obtain ⟨d,c,hc,he⟩ := homogeneous_relation hi
  let N := m*d
  have ht (j : ℕ) (g : G.Point K) :
      (G.regularL g r)^N * x^j ∈ piece G r (N + q*j) := by
    have h := clear_powers hc he (show (G.regularL g r)^m ∈ piece G r m by
      simpa only [one_mul] using piece_pow (piece_gen r g) m) (hu g) j
    rwa [← pow_mul] at h
  let e := d*2^N
  have hn : d*2^N ≤ 2^e := Nat.lt_two_pow_self.le
  have hpow : x^(2^e : ℕ) = (x^d)^(2^N : ℕ) * x^(2^e-d*2^N : ℕ) := by
    rw [← pow_mul,← pow_add,Nat.add_sub_of_le hn]
  refine ⟨e,?_⟩
  rw [hpow,he,sum_pow_char_pow 2 N,Finset.sum_mul]
  apply Submodule.sum_mem
  intro i hi
  have hlt := Finset.mem_range.mp hi
  let j := i * 2^N + (2^e - d * 2^N)
  have hj : (d-i)*2^N+j = 2^e := by
    rw [show j = _ from rfl,← add_assoc,← Nat.right_distrib,
      Nat.sub_add_cancel hlt.le,Nat.add_sub_of_le hn]
  have hh := clear_coefficient (N := N) Nat.lt_two_pow_self.le (ht j)
    (Nat.mul_pos hq (Nat.sub_pos_of_lt hlt)) (hc i hlt)
  rw [mul_pow,← pow_mul x,mul_assoc,← pow_add]
  rwa [mul_assoc q,← Nat.left_distrib,hj] at hh

variable [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Given any normalized highest section of a dominant weight, a Frobenius
power of every section is a linear combination of products of translates
of that highest section. The products have exactly the required degree. -/
theorem section_power_of_minor (red : G.Reductive) (d : F.Data) (hμ : d.Dominant μ)
    (hr : F.Minor μ r) (x : A) (hx : x ∈ d.inducedSpace μ) :
    ∃ n : ℕ, x^(2^n : ℕ) ∈ piece G r (2^n) := by
  obtain ⟨n,m,hm⟩ := minor_denominator red hμ hr hx
  have hi := (section_integral red hμ hr hx).pow (2^n : ℕ)
  rw [mul_pow,← map_pow] at hi
  obtain ⟨e,he⟩ := clear_integral (Nat.two_pow_pos n) hi hm
  exact ⟨n+e,by rwa [pow_add,pow_mul]⟩

/-- Power-surjectivity for every dominant weight, including characters
of the center and the zero weight. -/
theorem section_power (red : G.Reductive) (d : F.Data) (hμ : d.Dominant μ)
    (x : A) (hx : x ∈ d.inducedSpace μ) :
    ∃ n : ℕ, x^(2^n : ℕ) ∈ Submodule.span K
      (Set.range fun g : Fin (2^n) → G.Point K => ∏ i, G.regularL (g i) (principalMinor red F d μ hμ)) :=
  section_power_of_minor red d hμ (principalMinor_spec red F d μ hμ) x hx

end
end LeviCheck.Power
