import CharTwo.BarNerveDegreeNormal

/-!
# Cohomology of the individual powers
Boundaries in degree zero form the zero subspace. For every positive
degree the quotient uses the image of the preceding differential on
one power, without mixing cohomological degrees.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
open Cochain
variable [Module.Finite K A]

namespace Degree
open Regular
variable {n m : ℕ}


abbrev closed (G : AffineGroup K A) (n : ℕ) := LinearMap.ker (coboundary G n)

theorem incl_closed (z : closed G n) : Regular.d G (incl G n z.val) = 0 := by
  rw [← incl_coboundary, show coboundary G n z.val = 0 from z.prop, map_zero]

theorem closed_iff {a : Power K A n} : a ∈ closed G n ↔ Regular.d G (incl G n a) = 0 := by
  rw [closed, LinearMap.mem_ker, ← incl_coboundary, ← map_zero (incl G (n+1)),
    (incl_injective G _).eq_iff]

variable [CharP K 2]

theorem closed_zero : closed G 0 = ⊤ := by
  exact top_unique fun a _ => LinearMap.mem_ker.mpr (coboundary_zero a)

def step (G : AffineGroup K A) (n : ℕ) : Power K A n →ₗ[K] closed G (n+1) :=
  (coboundary G n).codRestrict _ fun x => LinearMap.mem_ker.mpr (coboundary_sq x)

def exactSpace (G : AffineGroup K A) : (n : ℕ) → Submodule K (closed G n)
  | 0 => ⊥
  | n+1 => LinearMap.range (step G n)

theorem exactSpace_zero (G : AffineGroup K A) : exactSpace G 0 = ⊥ := rfl

theorem exactSpace_succ {z : closed G (n+1)} : z ∈ exactSpace G (n+1) ↔
    ∃ a : Power K A n, coboundary G n a = z.val := by
  exact ⟨fun ⟨a,h⟩ => ⟨a,congrArg Subtype.val h⟩,fun ⟨a,h⟩ => ⟨a,Subtype.ext h⟩⟩

theorem exactSpace_iff {z : closed G n} :
    z ∈ exactSpace G n ↔ ∃ f : Regular G, Regular.d G f = incl G n z.val := by
  cases n with
  | zero =>
    rw [exactSpace_zero, Submodule.mem_bot]
    constructor
    · rintro rfl
      exact ⟨0, by rw [map_zero]; exact (map_zero _).symm⟩
    · rintro ⟨f,h⟩
      have e := coeff_d_zero f
      rw [h, incl_same] at e
      exact Subtype.ext e
  | succ n =>
    rw [exactSpace_succ]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨incl G n a, by rw [← incl_coboundary,ha]⟩
    · rintro ⟨f,h⟩
      exact ⟨f.coeff n,by rw [← coeff_d, h, incl_same]⟩

def cycle (G : AffineGroup K A) (n : ℕ) : closed G n →ₗ[K] Cycles G :=
  ((incl G n).comp (closed G n).subtype).codRestrict (Cycles G).toSubmodule incl_closed

theorem cycle_val (z : closed G n) : (cycle G n z).val = incl G n z.val := rfl

def toGrade (G : AffineGroup K A) (n : ℕ) : closed G n →ₗ[K] grade G n :=
  ((classOf G).toLinearMap.comp (cycle G n)).codRestrict (grade G n)
    fun z => mem_grade.mpr ⟨cycle G n z, incl_degree _,rfl⟩

theorem toGrade_val (z : closed G n) : (toGrade G n z).val = classOf G (cycle G n z) := rfl

theorem toGrade_surjective (G : AffineGroup K A) (n : ℕ) : Function.Surjective (toGrade G n) := by
  intro x
  obtain ⟨z,hz,e⟩ := mem_grade.mp x.prop
  have h : z.val.coeff n ∈ closed G n := by
    rw [closed_iff, incl_coeff hz]
    exact z.prop
  refine ⟨⟨_,h⟩, Subtype.ext ?_⟩
  rw [toGrade_val, ← e]
  exact congrArg (classOf G) (Subtype.ext (incl_coeff hz))

theorem toGrade_ker (G : AffineGroup K A) (n : ℕ) :
    exactSpace G n = LinearMap.ker (toGrade G n) := by
  ext z
  rw [exactSpace_iff, LinearMap.mem_ker, Subtype.ext_iff, toGrade_val]
  exact (cls_zero (Dual.augmentation G) (functions G) (z := cycle G n z)).symm

/-- The ordinary quotient of cycles on the n-fold power by actual coboundaries. -/
abbrev PowerH (G : AffineGroup K A) (n : ℕ) := closed G n ⧸ exactSpace G n

def classMap (G : AffineGroup K A) (n : ℕ) : closed G n →ₗ[K] PowerH G n :=
  (exactSpace G n).mkQ

def gradeEquiv (G : AffineGroup K A) (n : ℕ) : PowerH G n ≃ₗ[K] grade G n :=
  (Submodule.quotEquivOfEq _ _ (toGrade_ker G n)).trans
    ((toGrade G n).quotKerEquivOfSurjective (toGrade_surjective G n))

theorem gradeEquiv_class (z : closed G n) :
    (gradeEquiv G n (classMap G n z)).val = classOf G (cycle G n z) := rfl

theorem classMap_surjective (G : AffineGroup K A) (n : ℕ) : Function.Surjective (classMap G n) :=
  (exactSpace G n).mkQ_surjective

theorem classMap_eq {x y : closed G n} : classMap G n x = classMap G n y ↔ x-y ∈ exactSpace G n :=
  Submodule.Quotient.eq _

theorem degree_zero (x y : closed G 0) : classMap G 0 x = classMap G 0 y ↔ x = y := by
  rw [classMap_eq, exactSpace_zero, Submodule.mem_bot, sub_eq_zero]

end Degree

end
end CharTwo.Bar.Nerve
