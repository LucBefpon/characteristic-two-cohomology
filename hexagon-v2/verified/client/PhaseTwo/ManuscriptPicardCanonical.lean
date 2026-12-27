import PhaseTwo.ManuscriptPicardRatio
import PhaseTwo.ManuscriptPicardFactors

/-!
# Character of the canonical module by descent of the determinant

The determinant has no common zero on the group. Evaluating a top
multiderivation on the same tuples and taking its ratio with this
determinant identifies the multiderivation module with the inverse ideal.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical
open Module CharTwo CharTwo.AffineGroup.OrbitRank
open _root_.PhaseTwo.ManuscriptVolume _root_.PhaseTwo.OrbitFieldGradedLocal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K R A ι : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {p : R →ₐ[K] K} {f : R →ₐ[K] A}

variable {M L : Type} [CommGroup M] [Field L] [Algebra R L] [IsFractionRing R L]
    {E : Grading f.toRingHom M} {c : M}
    {I J : Submodule R L} {h : I * J = 1}
    [IsDomain A] {W : (ι → R) → A}

def Saturated (E : Grading f.toRingHom M) : Prop :=
  ∀ a b, b ≠ 0 → E.eig 1 b → E.eig 1 (a*b) → E.eig 1 a

variable [Fintype ι] [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K A]

theorem descent_poly (q : Factors E c h) (he : Saturated E) (hw : Frame f W)
    (hc : ∀ s, E.eig c (W s)) : Nonempty (J ≃ₗ[R] poly K ι R) := by
  have hi : Function.Injective f := E.injective
  choose b hb using fun j s => Grading.base_product (hc s) (q.hv j)
  have hb' (j : J) (s : ι → R) : f (b j s) = q.v j * W s := (hb j s).trans (mul_comm _ _)
  let l : J →ₗ[R] poly K ι R :=
    { toFun := fun j => ⟨b j,hw.adapt hi (hb' j)⟩
      map_add' := fun i j => by
        apply Subtype.ext
        funext s
        change b (i+j) s = b i s + b j s
        apply hi
        rw [map_add,hb',hb',hb',show q.v (i+j) = _ from q.opposite.add i j,add_mul]
        rfl
      map_smul' := fun r j => by
        apply Subtype.ext
        funext s
        change b (r • j) s = r * b j s
        apply hi
        rw [map_mul,hb',hb',show q.v (r • j) = _ from q.opposite.smul r j,mul_assoc]
        rfl }
  obtain ⟨s,hs⟩ := hw.somewhere
  refine ⟨LinearEquiv.ofBijective l ⟨fun i j hij => ?_,fun P => ?_⟩⟩
  · apply q.opposite.inj
    change q.v i = q.v j
    apply mul_right_cancel₀ hs
    rw [← hb',← hb']
    exact congrArg f (congrFun (congrArg Subtype.val hij) s)
  obtain ⟨a,ha⟩ := hw.ratio P
  obtain ⟨_,j,_,hj⟩ := q.some_pair
  have hz (i : I) : ∃ r, f r = q.u i * a := by
    apply (E.image _).mp
    apply he _ (W s * q.v j) (mul_ne_zero hs hj)
    · exact (E.image _).mpr (Grading.base_product (hc s) (q.hv j))
    rw [show q.u i * a * (W s * q.v j) = (q.u i * q.v j) * (a * W s) by ring,← ha]
    exact (E.image _).mpr ⟨pair h i j * P.val s, by rw [map_mul,q.eq]; rfl⟩
  obtain ⟨j,hj⟩ := q.lift hz
  refine ⟨j,Subtype.ext (funext fun t => ?_)⟩
  change b j t = P.val t
  apply hi
  rw [hb',ha,hj]

variable [IsDomain R]

theorem canonical_class (he : Saturated E) (hw : Frame f W) (hc : ∀ s, E.eig c (W s))
    {ϕ : ClassGroup R ≃* M} (hϕ : ∀ z d, ϕ z = d ↔ E.Classifies z d) :
    ∃ I : Grading.FractionUnits R, Nonempty (I.val ≃ₗ[R] canonical K ι R) ∧
      ϕ (Grading.classMap I) = c := by
  obtain ⟨I,hI,hr⟩ := (hϕ _ _).mp (ϕ.apply_symm_apply c)
  obtain ⟨q⟩ := extract_factors I.mul_inv hr
  obtain ⟨e⟩ := descent_poly q he hw hc
  exact ⟨I,⟨(pairedDual I.mul_inv).trans e.dualMap.symm⟩,(hϕ _ _).mpr ⟨I,rfl,hr⟩⟩

end PhaseTwo.ManuscriptPicard
