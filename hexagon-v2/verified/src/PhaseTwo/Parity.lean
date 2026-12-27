import PhaseTwo.ParityHomotopy

/-!
# The contraction obstruction without Chow groups

Over the imperfect extension F = k(a,b), a singular-vector test on a
family of involutions rules out an affine-line contraction of any affine
variety through which that family factors. In particular it rules out
stable abstract isomorphism of the involutions and restricted nullcone.
-/
namespace PhaseTwo.Parity
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ChowObstruction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k A F : Type} [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    {M : AffineGroup k A} {a b : F}

theorem Test.blocks_contraction [CharP F 2] (h : Test M a b)
    (ha : PurelyInsepQuadFormAniso a b) (hF : FinitePowers (Polynomial F))
    {S : Type} [CommRing S] [Algebra k S] (i : A →ₐ[k] S)
    (p : S →ₐ[k] Three a b) (hp : p.comp i = h.x.eval) :
    ¬ A1Contractible k S := by
  intro hc
  obtain ⟨e,he⟩ := one_vertex a b
  obtain ⟨z,h₀,h₁⟩ := contract_paths (G := M) hc i p ((e.restrictScalars k).comp p)
  have h₀' : Point.extend (evaluate k (0 : Three a b)) z = h.x := h₀.trans (Point.ext hp)
  have h₁' : Point.extend (evaluate k (1 : Three a b)) z =
      Point.extend (e.restrictScalars k) h.x := by
    rw [h₁]
    apply Point.ext
    exact congrArg ((e.restrictScalars k).comp) hp
  apply no_path ha hF (values F z ∘ h.u) (values F z ∘ h.v)
  · intro i
    rw [Function.comp_apply,← values_evaluate,h₀',h.transverse]
  · rw [Function.comp_apply,← values_evaluate,h₀',h.regular]
  · rw [Function.comp_apply,← values_evaluate,h₁',values_extend,h.transverse,he]
  exact (quad_map (values F z) a b h.u h.v).symm.trans
    ((congrArg (values F z) h.singular).trans (map_zero _))

theorem Test.not_contractible [CharP F 2] (h : Test M a b)
    (ha : PurelyInsepQuadFormAniso a b) (hF : FinitePowers (Polynomial F)) :
    ¬ A1Contractible k M.Involutions := by
  let := three_reduced a b
  exact h.blocks_contraction ha hF (Inversion.restrict M.σ)
    (M.involutionPoints.symm ⟨h.x,h.involution⟩) rfl

variable [CharP k 2] [IsAlgClosed k]

theorem rational_blocks_contraction (h : RationalTest M)
    {S : Type} [CommRing S] [Algebra k S] (i : A →ₐ[k] S)
    (p : S →ₐ[k] Three (parameter k 0) (parameter k 1)) (hp : p.comp i = h.x.eval) :
    ¬ A1Contractible k S := by
  let R := MvPolynomial (Fin 2) k
  let : CharP R 2 := charP_of_injective_ringHom (MvPolynomial.C_injective _ k) 2
  let : CharP (Imperfect k) 2 :=
    charP_of_injective_algebraMap (IsFractionRing.injective R (Imperfect k)) 2
  exact h.blocks_contraction (ratFunc2_purelyInsepQuadFormAniso k)
    (finite_polynomial_powers k R (Imperfect k)) i p hp

theorem rational_not_contractible (h : RationalTest M) : ¬ A1Contractible k M.Involutions := by
  let : CharP (Imperfect k) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Imperfect k)).injective 2
  let := three_reduced (parameter k 0) (parameter k 1)
  exact rational_blocks_contraction h (Inversion.restrict M.σ)
    (M.involutionPoints.symm ⟨h.x,h.involution⟩) rfl

theorem not_stably_isomorphic [Algebra.FiniteType k A] (h : RationalTest M) :
    ¬ StableAbstractVarietyIso k M :=
  fun he => rational_not_contractible h (stableAbstractVarietyIso_implies_a1Contractible M he)

theorem not_isomorphic [Algebra.FiniteType k A] (h : RationalTest M) :
    ¬ AbstractVarietyIso k M :=
  fun he => rational_not_contractible h (abstractVarietyIso_implies_a1Contractible M he)

end
end PhaseTwo.Parity
