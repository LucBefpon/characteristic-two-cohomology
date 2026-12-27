import PhaseTwo.KernelFieldTest

/-! # One nonzero parameter tests the entire rational line -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open CharTwo.AstraSprint Polynomial
open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (x : Null G) {φ : (additiveLine K).Hom G}
    (hφ : Canonical red x φ)

omit [Algebra.FiniteType K A] in
def value (φ : (additiveLine K).Hom G) (t : K) : Invol G :=
  ⟨φ.point (linePoint K t),by
    rw [sq,← map_mul,← linePoint_add,show t + t = 0 by rw [← two_mul,show (2 : K) = 0 by simp,zero_mul],linePoint_zero,map_one]⟩

variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem scale_extend (t : K) :
    extendNull red L (scale x t) = scale (extendNull red L x) (algebraMap K L t) := by
  apply Subtype.ext
  apply vector_ext
  intro a
  rw [extendNull_vector]
  change algebraMap K L (t * x.val.val.lin a) =
    algebraMap K L t * (extendNull red L x).val.val.lin (1 ⊗ₜ[K] a)
  rw [extendNull_vector,map_mul]

theorem scaled_closed [IsAlgClosed L] {t : K} {y : Invol G} (hp : Pair red (scale x t) y) :
    extendGroup L y = expPoint (red.extendField L)
      (scale (extendNull red L x) (algebraMap K L t)) := by
  rw [← scale_extend]
  exact ((pair_closed _ _ _).mp ((pair_extend L red _ _).mpr hp)).symm

omit [CharP L 2] in
theorem rescale {t : K} (ht : t ≠ 0) {y z : Invol G}
    (hy : Pair red x y) (hz : Pair red (scale x t) z) :
    Fixes x z ↔ Fixes x y := by
  let E := AlgebraicClosure K
  have hp := (pair_extend E red _ _).mpr hy
  rw [← fixes_extend E red x z,← fixes_extend E red x y,fixes_closed _ _ _ hp,
    scaled_closed red x E hz]
  have hn := (map_ne_zero_iff _ (algebraMap K E).injective).mpr ht
  rw [← DLine.nonzero_scalar _ _ hn,DLine.FixesAt]
  simp only [DLine.at_scalar]
  rfl

include hφ
omit [CharP L 2] in
theorem value_pair (t : K) : Pair red (scale x t) (value φ t) := by
  have h := SquarePair.Paired.map hφ (aeval t)
  rw [ray_ground] at h
  have he : (aeval t).comp (pathPoint φ) =
      involutionEval (value φ t).val (value φ t).property := by
    apply AlgHom.ext
    intro b
    obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
    rfl
  rw [he] at h
  exact h

omit [CharP L 2] in
theorem value_one : Pair red x (value φ 1) := by
  have h := value_pair red x hφ 1
  rwa [show scale x 1 = x from Subtype.ext (one_smul K x.val)] at h

omit [CharP L 2] in
theorem value_test {t : K} (ht : t ≠ 0) : Fixes x (value φ t) ↔ Fixes x (value φ 1) :=
  rescale red x ht (value_one red x hφ) (value_pair red x hφ t)

omit [CharP L 2] in
theorem value_all : (∀ t, Fixes x (value φ t)) ↔ Fixes x (value φ 1) := by
  refine ⟨fun h => h 1,fun h t => ?_⟩
  by_cases ht : t = 0
  · intro v _
    change localAd (φ.point (linePoint K t)) v = v
    rw [ht,linePoint_zero,map_one,localAd_one]
  exact (value_test red x hφ ht).mpr h

end
end PhaseTwo.KernelField
