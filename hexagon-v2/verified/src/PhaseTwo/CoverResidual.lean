import PhaseTwo.CoverFunctions
import PhaseTwo.CoverInterpolationFull

/-!
# The reduced double tensor product

The automorphisms of a normal algebraic extension detect equality
after reduction. We apply this only in the first step of descent.
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

open _root_.PhaseTwo.RegularLift

abbrev DoubleReduction (K L : Type) [Field K] [Field L] [Algebra K L] :=
  (L ⊗[K] L) ⧸ nilradical (L ⊗[K] L)

def reduceDouble (K L : Type) [Field K] [Field L] [Algebra K L] :
    L ⊗[K] L →ₐ[L] DoubleReduction K L :=
  Ideal.Quotient.mkₐ L _

def residue (σ : L ≃ₐ[K] L) : DoubleReduction K L →ₐ[L] L :=
  Ideal.Quotient.liftₐ _ (test σ (AlgHom.id L L)) (fun _ hx =>
    isNilpotent_iff_eq_zero.mp ((mem_nilradical.mp hx).map _))

theorem residue_reduce (σ : L ≃ₐ[K] L) (z : L ⊗[K] L) :
    residue σ (reduceDouble K L z) = σ.symm (specialize σ L z) :=
  test_apply σ (AlgHom.id L L) z

theorem residue_sample (σ : L ≃ₐ[K] L) (x : Y.Point L) (z : L ⊗[K] B) :
    residue σ (reduceDouble K L (sample K x z)) = σ.symm (x.eval (specialize σ B z)) := by
  rw [residue_reduce,sample,specialize_map]

variable [Normal K L]

theorem residue_ext {x y : DoubleReduction K L} (he : ∀ σ, residue σ x = residue σ y) : x = y := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective L _ x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective L _ y
  change reduceDouble K L a = reduceDouble K L b
  rw [← sub_eq_zero,← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_nilradical.mpr
  apply nil_difference
  intro σ
  apply σ.symm.injective
  rw [← residue_reduce,← residue_reduce]
  exact he σ

omit [Algebra K B] [IsScalarTower K L B] in
theorem residue_point_ext {x y : Y.Point (DoubleReduction K L)}
    (h : ∀ σ, Point.extend (residue σ) x = Point.extend (residue σ) y) : x = y :=
  Point.ext (AlgHom.ext fun b => residue_ext fun σ =>
    congrArg (fun z : Y.Point L => z.eval b) (h σ))

variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] [Algebra.FiniteType L B]

theorem residual_coordinates (hπ : SchemeCover π) (t : ∀ σ : L ≃ₐ[K] L, Lift π σ) (b : B) :
    ∃ f ∈ values (points Y) ((reduceDouble K L).toRingHom.comp (rightScalar K L)),
      ∀ (σ : L ≃ₐ[K] L) (x : Y.Point L), residue σ (f x) = ((t σ).points.symm x).eval b := by
  obtain ⟨z,hz⟩ := interpolate_cover hπ t b
  refine ⟨_,post (sample_mem Y z) (reduceDouble K L).toRingHom,fun σ x => ?_⟩
  change residue σ (reduceDouble K L (sample K x z)) = _
  rw [residue_sample,hz]
  apply σ.injective
  rw [σ.apply_symm_apply,← (t σ).eval,(t σ).points.apply_symm_apply]

end
end PhaseTwo.CoverField
