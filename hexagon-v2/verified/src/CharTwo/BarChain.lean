import CharTwo.BarDiagonal
import CharTwo.Cohomology

/-!
# The comparison of differentials

The quadratic compatibility condition tests only linear functions on the
augmentation ideal. It identifies the polynomial differential of each
linear function with evaluation on the associative square. The full
chain map, including repeated substitutions, follows from that identity.
-/

namespace CharTwo.Bar
noncomputable section
open MvPolynomial Cochain

variable {K V ι : Type} [Field K] [NonUnitalRing V] [Module K V] [Fintype ι]
  (v : ι → V) (D : Differential K (MvPolynomial ι K))

/-- The restricted square on the family agrees with multiplication in
the distribution algebra, as an identity of polynomials. -/
def SquareCompatible : Prop :=
  ∀ f : V →ₗ[K] K, ∑ i, D.d (X i) * C (f (v i)) =
    ∑ i, ∑ j, X i * X j * C (f (v i * v j))

omit [Fintype ι] in
private theorem expand_coeff {s : Finset (ι →₀ ℕ)} {p : MvPolynomial ι K}
    (hs : p.support ⊆ s) :
    p = ∑ a ∈ s, C (lcoeff K a p) * monomial a 1 := by
  classical
  calc
    p = ∑ a ∈ p.support, monomial a (p.coeff a) := p.as_sum
    _ = ∑ a ∈ s, monomial a (p.coeff a) := Finset.sum_subset hs <| by
      intro a _ ha
      rw [notMem_support_iff.mp ha, map_zero]
    _ = _ := by simp [C_mul_monomial]

/-- Extending the coefficient identity to polynomial-valued functionals
only requires finitely many monomials, even when `V` has infinite rank. -/
theorem SquareCompatible.extend {v : ι → V} {D : Differential K (MvPolynomial ι K)}
    (h : SquareCompatible v D) (L : V →ₗ[K] MvPolynomial ι K) :
    ∑ i, D.d (X i) * L (v i) = ∑ i, ∑ j, X i * X j * L (v i * v j) := by
  classical
  let s := (Finset.univ.biUnion fun i => (L (v i)).support) ∪
    (Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (L (v i * v j)).support)
  have hs (i : ι) : (L (v i)).support ⊆ s := by
    intro a ha
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)
  have ht (i j : ι) : (L (v i * v j)).support ⊆ s := by
    intro a ha
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩⟩)
  calc
    _ = ∑ a ∈ s, (∑ i, D.d (X i) * C (((lcoeff K a).comp L) (v i))) * monomial a 1 := by
      simp only [Finset.sum_mul, LinearMap.comp_apply]
      rw [Finset.sum_comm (s := s)]
      exact Finset.sum_congr rfl fun i _ => by
        simpa only [Finset.mul_sum, mul_assoc] using
          congrArg (D.d (X i) * ·) (expand_coeff (hs i))
    _ = ∑ a ∈ s, (∑ i, ∑ j, X i * X j *
        C (((lcoeff K a).comp L) (v i * v j))) * monomial a 1 := by
      exact Finset.sum_congr rfl fun a _ => congrArg (· * monomial a 1) (h _)
    _ = _ := by
      simp only [Finset.sum_mul, LinearMap.comp_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        conv_rhs => rw [expand_coeff (ht i j), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

variable [IsScalarTower K V V] [SMulCommClass K V V]

/-- The first adjacent product contributes the second term. The other
products come from the differential of the shifted cochain. -/
theorem diagonal_shift_d (f : Cochain K V) (x : V) :
    diagonal v (shift x (d K V f)) = diagonal v (d K V (shift x f)) +
      ∑ j, X j * diagonal v (shift (x * v j) f) := by
  let p := shift x (d K V f) - d K V (shift x f)
  have h : ∀ l, p l = Raw.prepend x f.val l := by
    intro l
    rw [show p = _ from rfl, Cochain.sub_apply, shift_apply, d_cons, add_sub_cancel_left]
  have hs (y : V) : shift y p = shift (x * y) f := by
    ext l
    rw [shift_apply, h]
    rfl
  have hp := diagonal_rec v p
  rw [h, Raw.prepend_nil, map_zero, zero_add] at hp
  simp only [hs] at hp
  unfold p at hp
  rw [map_sub] at hp
  exact sub_eq_iff_eq_add'.mp hp

theorem diagonal_chain (h : SquareCompatible v D) (f : Cochain K V) :
    D.d (diagonal v f) = diagonal v (d K V f) := by
  obtain ⟨n, hn⟩ := f.bounded
  induction n generalizing f with
  | zero =>
    have hf : f ∈ piece K V 0 := fun l hl => hn l (Nat.pos_of_ne_zero hl)
    rw [of_mem_piece_zero hf, AlgHom.commutes, Derivation.map_algebraMap, d_algebraMap, map_zero]
  | succ n ih =>
    rw [diagonal_rec, map_add, C_eq_algebraMap, Derivation.map_algebraMap, zero_add,
      map_sum, diagonal_rec v (d K V f), d_nil, map_zero, zero_add]
    have he := h.extend (firstDiagonal v f)
    change ∑ i, D.d (X i) * diagonal v (shift (v i) f) =
      ∑ i, ∑ j, X i * X j * diagonal v (shift (v i * v j) f) at he
    simp only [D.product, ih (f := shift _ f) (hn.shift _), diagonal_shift_d, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    simpa only [mul_assoc, mul_comm (D.d (X _))] using he

/-- Diagonal restriction on cycles. -/
def diagonalCycles (h : SquareCompatible v D) : cycles K V →ₐ[K] D.cycles :=
  ((diagonal v).comp (cycles K V).val).codRestrict D.cycles <| by
    intro z
    change D.d (diagonal v z.val) = 0
    rw [diagonal_chain v D h, d_cycle, map_zero]

/-- Natural multiplicative comparison on cohomology, before proving
bijectivity. -/
def compare (h : SquareCompatible v D) : H K V →ₐ[K] D.H :=
  Ideal.Quotient.liftₐ (boundaries K V) (D.cls.comp (diagonalCycles v D h)) <| by
    rintro z ⟨f, hf⟩
    apply D.cls_eq_zero_iff.mpr
    exact ⟨diagonal v f, (diagonal_chain v D h f).trans (congrArg (diagonal v) hf)⟩

@[simp] theorem compare_cls (h : SquareCompatible v D) (z : cycles K V) :
    compare v D h (cls K V z) = D.cls (diagonalCycles v D h z) := rfl

theorem compare_mem (h : SquareCompatible v D) {p : ℕ} {x : H K V}
    (hx : x ∈ degree K V p) :
    compare v D h x ∈ D.piece (homogeneousSubmodule ι K p) := by
  obtain ⟨z, hz, rfl⟩ := mem_degree.mp hx
  exact D.mem_piece.mpr ⟨diagonalCycles v D h z,
    (mem_homogeneousSubmodule _ _).mpr (diagonal_homogeneous v hz), rfl⟩

end
end CharTwo.Bar
