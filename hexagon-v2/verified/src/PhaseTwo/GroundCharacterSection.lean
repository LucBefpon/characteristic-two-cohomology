import PhaseTwo.GroundCharacterScalar
import PhaseTwo.UpperFieldValues

/-! # Weights on sections of the twisted group under left translation -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]

theorem original (P : Submodule K A) :
    extendSpace (Scalar.Extends.original K L A) P = P.baseChange L := by
  apply Submodule.ext
  intro x
  rw [mem_extendSpace,ABFamily.piece_iff]
  simp only [original_part]

theorem left_scalar (a : A) :
    (G.extendField L).leftRegular.ρ (Scalar.incl K L A a) =
      (Scalar.Extends.original K L A).coactionMap A (G.leftRegular.ρ a) := by
  apply (Scalar.Extends.original K L A).coaction_of_point
  intro R _ _ _ _ p g
  let y : (G.extendField L).Point R := ⟨p⟩
  change (Scalar.Extends.original K L A).point
      ((G.extendField L).leftRegular.point y.eval g) =
    G.leftRegular.point (G.restrictPoint L R y).eval (G.restrictPoint L R g)
  rw [(G.extendField L).leftRegular_point,G.leftRegular_point,← map_inv,← map_mul]
  rfl

variable [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)

omit [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L] in
theorem left_value (x : L ⊗[K] Relative.Twist K A) (g u : (G.extendField L).Point L) :
    points G L ((G.frobeniusTwist.extendField L).leftRegular.act
      ((G.relativeFrobenius.scalarExtension L).point u) x) g = points G L x (u⁻¹ * g) := by
  let p := (G.relativeFrobenius.scalarExtension L).point (R := L)
  let J := G.frobeniusTwist.extendField L
  change J.regular (J.leftRegular.act (p u) x) (p g) = J.regular x (p (u⁻¹*g))
  rw [← AlgebraAction.act_rep,J.leftRegular_points,J.regular_left,map_mul,map_inv]

include hs in
theorem left_iff (μ b : F.P) {f : d.nabla μ} {x : L ⊗[K] Relative.Twist K A}
    (hx : ∀ g, points G L x g = f.val g ^ 2) :
    x ∈ (space σ G.frobeniusTwist.leftRegular b).baseChange L ↔
      f ∈ d.schemeWeight (Induced.rep ((G.extendField L).separating_of_smooth
        (red.extendField L).smooth) d.weights μ) b := by
  rw [← original,scalar_test hs _ (left_scalar (G := G.frobeniusTwist) (L := L)),
    d.schemeWeight_eq,d.eig_iff,Induced.onPoints]
  apply forall_congr'
  intro t
  constructor
  · intro he
    apply Subtype.ext
    funext g
    apply frobenius_inj L 2
    change f.val ((F.T.τ t)⁻¹*g)^2 = ((character b t : L) * f.val g)^2
    rw [← hx,← left_value,he,map_smul,Pi.smul_apply,hx,smul_eq_mul,mul_pow]
  intro he
  apply points_injective red.smooth
  funext g
  have he' : f.val ((F.T.τ t)⁻¹*g) = (character b t : L) * f.val g :=
    congrFun (congrArg Subtype.val he) g
  rw [left_value,map_smul,Pi.smul_apply,smul_eq_mul,hx,hx,he',mul_pow]

end
end PhaseTwo.GroundCharacter
