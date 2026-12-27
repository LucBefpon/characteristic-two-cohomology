import CharTwo.CoverRank
import CharTwo.CentralImages

/-!
# The right-invariant algebra of Lemma 3.4

Take the full algebra of functions fixed by right multiplication by the
reduced stabilizer, over every test algebra. Its first-kernel invariant
subring is the ring of squares. The square-root identification of its
untwist with the original ring intertwines the rational left actions.
-/

namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]

private def squareMap (K B : Type) [Field K] [CharP K 2] [CommRing B] [Algebra K B] :
    B →ₐ[K] Untwist K (squares K B) where
  toFun x := Untwist.of K _ ⟨x^2, sq_mem K x⟩
  map_zero' := by
    rw [← map_zero (Untwist.of K (squares K B))]
    exact congrArg (Untwist.of K _) (Subtype.ext (zero_pow (by decide : 2 ≠ 0)))
  map_one' := by
    rw [← map_one (Untwist.of K (squares K B))]
    exact congrArg (Untwist.of K _) (Subtype.ext (one_pow 2))
  map_add' x y := by
    rw [← map_add]
    exact congrArg (Untwist.of K _) (Subtype.ext (AffineGroup.add_sq K x y))
  map_mul' x y := by
    rw [← map_mul]
    exact congrArg (Untwist.of K _) (Subtype.ext (mul_pow x y 2))
  commutes' c := by
    rw [Untwist.algebraMap_eq]
    exact congrArg (Untwist.of K _) (Subtype.ext (map_pow (algebraMap K B) c 2).symm)

variable [IsAlgClosed K] [Algebra.FiniteType K A] {G : AffineGroup K A}

omit [Algebra.FiniteType K A] in
private theorem squareMap_bijective [CharP A 2] [IsReduced A] (R : Subalgebra K A) :
    Function.Bijective (squareMap K R) := by
  constructor
  · intro x y h
    exact Subtype.ext (frobenius_inj A 2
      (congrArg (fun b : Untwist K (squares K R) => (Untwist.val b).val.val) h))
  intro b
  obtain ⟨x,hx⟩ := (mem_squares_iff (K := K) _).mp (Untwist.val b).property
  exact ⟨x, congrArg (Untwist.of K _) (Subtype.ext hx)⟩

private theorem square_action (s : G.Smooth) (X : G.AlgebraAction B) :
    ∃ Y : G.AlgebraAction (squares K B),
      Y.Equivariant X (squares K B).val ∧ Y.rep.FactorsFrobenius := by
  have hs : Symbol.Weights.Stable X.rep.onPoints (squares K B).toSubmodule := by
    intro g b hb
    rw [AlgebraAction.act_rep]
    exact map_mem_squares (X.act g) hb
  obtain ⟨Y, hY⟩ := AlgebraAction.exists_of_injective X (squares K B).val
    Subtype.val_injective (fun u b =>
      ⟨⟨_, Representation.stable_of_points (G.separating_of_smooth s) X.rep _ hs
        b.property u⟩, rfl⟩)
  refine ⟨Y, hY, (Representation.factors_iff_lie _ s).mpr ?_⟩
  intro b v
  apply Subtype.ext
  exact (AlgebraAction.Equivariant.on_deriv hY v b).symm.trans
    ((X.first_deriv b.val).mp (X.squares_le b.property) v)

/-- Lemma 3.4, first sentence. The second equality specifies the
inverse to square root, with the original element squared in R_y. -/
theorem lemma3_4_squares (X : G.AlgebraAction B) (y : B →ₐ[K] K) (s : G.Smooth) :
    let R := X.reducedRight y
    let Z := X.coverAction y s
    Z.firstInvariants = squares K R ∧
      ∃ (Y : G.AlgebraAction (squares K R)) (hf : Y.rep.FactorsFrobenius)
        (e : Untwist K (squares K R) ≃ₐ[K] R),
        Y.Equivariant Z (squares K R).val ∧
        RationalIso (Y.untwist s hf) Z e ∧
        ∀ a : R, (Untwist.val (e.symm a)).val = a^2 := by
  let := G.coordinate_char
  let := s.reduced
  let R := X.reducedRight y
  let Z := X.coverAction y s
  obtain ⟨Y, hY, hf⟩ := square_action s Z
  let f := AlgEquiv.ofBijective (squareMap K R) (squareMap_bijective R)
  refine ⟨X.cover_first y s, Y, hf, f.symm, hY, ?_, fun _ => rfl⟩
  have h : Z.Equivariant (Y.untwist s hf) f.toAlgHom := by
    apply AlgebraAction.equivariant_of_points (G.separating_of_smooth s)
    intro g a
    rw [AlgebraAction.untwist_act]
    apply (Untwist.of K _).symm.injective
    apply Subtype.ext
    exact (AlgebraAction.Equivariant.on_act hY g (Untwist.val (f a))).symm.trans
      (map_pow (Z.act g) a 2)
  exact rationalIso_of_equivariant h.reverse

end
end PhaseTwo.Manuscript
