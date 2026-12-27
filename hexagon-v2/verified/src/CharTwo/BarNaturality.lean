import CharTwo.BarComparison

/-!
# Naturality of the diagonal under change of Lie coordinates

The comparison commutes with every morphism of nonunital algebras that
sends the indicated family into the span of the target family. Neither
the proof of the polynomial substitution identity nor its conclusion
uses the size or perfection of the field.
-/
namespace CharTwo.Bar
noncomputable section
open MvPolynomial Cochain

variable {K V W ι κ : Type} [Field K] [NonUnitalRing V] [Module K V]
    [NonUnitalRing W] [Module K W] [Fintype ι] [Fintype κ]

/-- Pull a polynomial back along the matrix with rows `c i`. -/
def substitute (c : ι → κ → K) : MvPolynomial κ K →ₐ[K] MvPolynomial ι K :=
  aeval (fun j => ∑ i, X i * C (c i j))

omit [Fintype κ] in
@[simp] theorem substitute_X (c : ι → κ → K) (j : κ) :
    substitute c (X j) = ∑ i, X i * C (c i j) := aeval_X _ _

omit [Fintype κ] in
@[simp] theorem substitute_C (c : ι → κ → K) (a : K) : substitute c (C a) = C a := by
  rw [C_eq_algebraMap, AlgHom.commutes]
  rfl

variable (v : ι → V) (w : κ → W) (F : V →ₙₐ[K] W)
  (c : ι → κ → K) (hc : ∀ i, F (v i) = ∑ j, c i j • w j)

include hc in
theorem diagonal_natural (f : Cochain K W) :
    diagonal v (cochainMap F f) = substitute c (diagonal w f) := by
  obtain ⟨n, hn⟩ := f.bounded
  induction n generalizing f with
  | zero =>
    have hf : f ∈ piece K W 0 := fun l hl => hn l (Nat.pos_of_ne_zero hl)
    rw [of_mem_piece_zero hf, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes]
  | succ n ih =>
    have h (i : ι) : diagonal v (shift (v i) (cochainMap F f)) =
        ∑ j, C (c i j) * substitute c (diagonal w (shift (w j) f)) := by
      rw [show shift (v i) (cochainMap F f) = cochainMap F (shift (F (v i)) f) from rfl,
          ih (shift (F (v i)) f) (hn.shift _)]
      change substitute c (firstDiagonal w f (F (v i))) = _
      rw [hc, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, C_mul']
      rfl
    rw [diagonal_rec, diagonal_rec w f, map_add, substitute_C, map_sum]
    change C (f []) + _ = C (f []) + _
    simp only [h, map_mul, substitute_X, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

variable [IsScalarTower K V V] [SMulCommClass K V V]
    [IsScalarTower K W W] [SMulCommClass K W W]
    (D : Differential K (MvPolynomial ι K)) (E : Differential K (MvPolynomial κ K))
    (hD : SquareCompatible v D) (hE : SquareCompatible w E)

include hc hD hE

/-- Compatibility with the polynomial differentials follows from
the chain comparison and cochain-level surjectivity. -/
theorem substitute_chain (hs : Function.Surjective (diagonal (K := K) w))
    (p : MvPolynomial κ K) : D.d (substitute c p) = substitute c (E.d p) := by
  obtain ⟨f, rfl⟩ := hs p
  rw [← diagonal_natural v w F c hc, diagonal_chain v D hD, d_cochainMap,
    diagonal_natural v w F c hc, diagonal_chain w E hE]

/-- The naturality square on the two total cohomology algebras. -/
theorem compare_natural (hs : Function.Surjective (diagonal (K := K) w)) (x : H K W) :
    compare v D hD (map F x) =
      E.map D (substitute c) (substitute_chain v w F c hc D E hD hE hs) (compare w E hE x) := by
  obtain ⟨f, rfl⟩ := cls_surjective K W x
  rw [map_cls, compare_cls, compare_cls, E.map_cls]
  exact congrArg D.cls (Subtype.ext (diagonal_natural v w F c hc f.val))

theorem comparison_natural [CharP K 2] [LinearOrder ι] [LinearOrder κ]
    (P : PBW.Presentation K v) (Q : PBW.Presentation K w) (x : H K W) :
    comparison v D P hD (map F x) = E.map D (substitute c)
      (substitute_chain v w F c hc D E hD hE (PBW.diagonal_surjective w Q))
      (comparison w E Q hE x) :=
  compare_natural v w F c hc D E hD hE (PBW.diagonal_surjective w Q) x

end
end CharTwo.Bar
