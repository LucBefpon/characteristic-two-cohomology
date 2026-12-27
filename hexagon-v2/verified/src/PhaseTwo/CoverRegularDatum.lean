import PhaseTwo.CoverRegularResidue
import PhaseTwo.RegularLift

/-!
# The descent homomorphism on the full tensor product

A regular multiplicative lift is represented by a map into L ⊗[K] B.
It lies over the given target and recovers every semilinear lift.
All three assertions are tested on the prescribed regular families.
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

theorem recover (hy : Y.separating) {f : Y.Point L → Y.Point (L ⊗[K] L)}
    (hf : Family (points Y) (rightScalar K L) f) :
    ∃ z : B →ₐ[L] L ⊗[K] B, ∀ x b, sample K x (z b) = (f x).eval b := by
  let e := AlgEquiv.ofBijective (sampleMap K Y) (sample_bijective hy)
  refine ⟨e.symm.toAlgHom.comp hf.coordinates,fun x b => ?_⟩
  exact congrFun (congrArg Subtype.val (e.apply_symm_apply (hf.coordinates b))) x

theorem datum_of_family (hy : Y.separating) (t : ∀ σ : L ≃ₐ[K] L, Lift π σ)
    (f : Y.Point L →* Y.Point (L ⊗[K] L))
    (hf : Family (points Y) (rightScalar K L) f) (hπ : ∀ x, π.point (f x) = baseFamily π x)
    (hr : ∀ σ x, Point.extend (residue σ) (Point.extend (reduceDouble K L) (f x)) =
      (t σ).points.symm x) :
    ∃ d : Datum π, ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y := by
  obtain ⟨z,hz⟩ := recover hy hf
  have ho : z.comp π.pull = changed π := by
    apply AlgHom.ext
    intro a
    apply sample_ext hy
    intro x
    rw [AlgHom.comp_apply,hz,← Hom.point_eval,hπ,baseFamily_eval]
  have he (σ) (b) : specialize σ B (z b) = (t σ).auto b := by
    apply hy
    intro x
    apply σ.symm.injective
    rw [← residue_sample,hz]
    change (Point.extend (residue σ) (Point.extend (reduceDouble K L) (f x))).eval b = _
    rw [hr]
    apply σ.injective
    rw [σ.apply_symm_apply,← (t σ).eval,(t σ).points.apply_symm_apply]
  let d : Datum π := ⟨t,z,ho,he⟩
  have hd (x : Y.Point L) : d.transfer x = f x := Point.ext (AlgHom.ext (hz x))
  exact ⟨d,fun x y => by rw [hd,hd,hd,map_mul]⟩

variable [Normal K L] [IsAlgClosed L] [CharP L 2]
    [Algebra.FiniteType K A] [Algebra.FiniteType L B]

theorem perfect_datum (hπ : SchemeCover π) (hx : _root_.commutator (Y.Point L) = ⊤) :
    ∃ d : Datum π, ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y := by
  let t := fun σ => Classical.choice (lifts hπ σ)
  obtain ⟨f,hf,hπf,he⟩ := family_residue hπ t
  obtain ⟨u,⟨hu,hπu,huf⟩,_⟩ := lift_nil hπ.reductive hx hπ.reductive.smooth hπ.isogeny
    (rightScalar K L) (nilradical (L ⊗[K] L)) (fun _ h => mem_nilradical.mp h)
    (baseFamily π) (baseFamily_regular π) f hf hπf
  refine datum_of_family (Y.separating_of_smooth hπ.reductive.smooth) t u hu hπu ?_
  intro σ x
  exact (congrArg (Point.extend (residue σ)) (huf x)).trans (he σ x)

end
end PhaseTwo.CoverField
