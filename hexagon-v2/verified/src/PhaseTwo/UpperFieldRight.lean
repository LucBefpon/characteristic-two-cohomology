import PhaseTwo.UpperFieldLower
import PhaseTwo.GroundCostandard
import CharTwo.BaseAction
import CharTwo.SymbolFlag

/-! # Right translation and the equations for ground sections -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField GroundSection
variable {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)

omit [Algebra.FiniteType K A] [CharP K 2] [CharP L 2] [IsAlgClosed L] in
theorem right_scalar (a : A) :
    (G.extendField L).rightRegular.ρ (Scalar.incl K L A a) =
      (Scalar.Extends.original K L A).coactionMap A (G.rightRegular.ρ a) := by
  apply (Scalar.Extends.original K L A).coaction_of_point
  intro R _ _ _ _ p g
  change (G.restrictPoint L R (⟨p⟩ * g)).eval =
    (G.restrictPoint L R ⟨p⟩ * G.restrictPoint L R g).eval
  rw [map_mul]

variable (x : L ⊗[K] Relative.Twist K A)

omit [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L] in
theorem right_value (g u : (G.extendField L).Point L) :
    points G L ((G.frobeniusTwist.extendField L).rightRegular.act
      ((G.relativeFrobenius.scalarExtension L).point u) x) g = points G L x (g * u) := by
  let p := (G.relativeFrobenius.scalarExtension L).point (R := L)
  let J := G.frobeniusTwist.extendField L
  change J.regular (J.rightRegular.act (p u) x) (p g) = J.regular x (p (g*u))
  rw [← AlgebraAction.act_rep,J.rightRegular_points,J.regular_right,map_mul]

include red in
theorem right_scalar_iff (u : (G.extendField L).Point L) (c : L) :
    (G.frobeniusTwist.extendField L).rightRegular.act
      ((G.relativeFrobenius.scalarExtension L).point u) x = c • x ↔
    ∀ g, points G L x (g * u) = c * points G L x g := by
  constructor
  · intro h g
    rw [← right_value,h,map_smul,Pi.smul_apply,smul_eq_mul]
  intro h
  apply points_injective red.smooth
  funext g
  rw [right_value,h,map_smul,Pi.smul_apply,smul_eq_mul]

include hs red in
theorem right_lower :
    x ∈ ((hs.lower red d).incl.scalarExtension L).invariants
      (G.frobeniusTwist.extendField L).rightRegular ↔
    ∀ g, ∀ u ∈ d.weights.lower, points G L x (g*u⁻¹) = points G L x g := by
  rw [invariants_points (hs.lower_sep red d)]
  constructor
  · intro h g u hu
    obtain ⟨y,hy⟩ := (hs.lower_image red d u⁻¹).mpr (unipotents_inv hu)
    have e := (right_scalar_iff red x u⁻¹ 1).mp (by rw [← hy,h,one_smul]) g
    rwa [one_mul] at e
  intro h y
  obtain ⟨u,hu⟩ := (frobTransport red L).points.surjective
    (((hs.lower red d).incl.scalarExtension L).point y)
  rw [frob_points] at hu
  have hm := (hs.lower_image red d u).mp ⟨y,hu.symm⟩
  rw [← hu]
  apply Eq.trans _ (one_smul L x)
  apply (right_scalar_iff red x u 1).mpr
  intro g
  rw [one_mul]
  simpa only [inv_inv] using h g u⁻¹ (unipotents_inv hm)

end PhaseTwo.UpperField
