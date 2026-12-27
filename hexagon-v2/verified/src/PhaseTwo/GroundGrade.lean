import PhaseTwo.GroundJets
import CharTwo.LocalWeighted

/-!
# Leading products on the reduced cone

If a function vanishes below degree m, its product with any function
has m-th component given by multiplication by the constant component.
The action preserves every homogeneous piece, including over an
inseparable extension.
-/
namespace PhaseTwo.Ground
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

open MvPolynomial

theorem degree_mul {i j : ℕ} {x y : G.Cone} (hx : x ∈ G.coneDegree i)
    (hy : y ∈ G.coneDegree j) : x*y ∈ G.coneDegree (i+j) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a*b,(mem_homogeneousSubmodule _ _).mpr
    (((mem_homogeneousSubmodule _ _).mp ha).mul ((mem_homogeneousSubmodule _ _).mp hb)),
    map_mul G.polyD.restrict _ _⟩

theorem degree_act (s : G.Smooth) (g : G.Point K) {i : ℕ} {x : G.Cone}
    (hx : x ∈ G.coneDegree i) : (G.coneAction s).act g x ∈ G.coneDegree i := by
  obtain ⟨a,ha,rfl⟩ := hx
  change (G.coneAction s).act g (G.polyD.restrict a) ∈ _
  rw [G.cone_act,actN,Hom.pullN_restrict]
  refine ⟨_,(mem_homogeneousSubmodule _ _).mpr (Local.map_homogeneous _ ?_
    ((mem_homogeneousSubmodule _ _).mp ha)),rfl⟩
  intro j
  rw [Hom.pullQ_X]
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X K i).mul (isHomogeneous_C _ _)

variable [Infinite K]

theorem projection_act (s : G.Smooth) (g : G.Point K) (q : ℕ) (x : G.Cone) :
    coneProj G q ((G.coneAction s).act g x) = (G.coneAction s).act g (coneProj G q x) := by
  obtain ⟨n,hn⟩ := coneProj_decompose G x
  rw [← hn,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr := coneProj_mem_coneDegree G r x
  rw [coneProj_on_coneDegree G q _ (degree_act s g hr),coneProj_on_coneDegree G q _ hr]
  split
  · rfl
  exact (map_zero _).symm

theorem leading_product {m : ℕ} {x : G.Cone}
    (hx : ∀ i, i < m → coneProj G i x = 0) (y : G.Cone) :
    coneProj G m (x*y) = coneProj G m x * coneProj G 0 y := by
  obtain ⟨n,hn⟩ := coneProj_decompose G x
  obtain ⟨k,hk⟩ := coneProj_decompose G y
  rw [← hn,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i < m
  · rw [hx i hi,zero_mul,map_zero,zero_mul]
  rw [← hk,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a := coneProj_mem_coneDegree G i x
  have b := coneProj_mem_coneDegree G j y
  rw [coneProj_on_coneDegree G m _ (degree_mul a b),coneProj_on_coneDegree G m _ a,
    coneProj_on_coneDegree G 0 _ b]
  by_cases he : m = i
  · subst i
    by_cases hj : 0 = j
    · subst j
      simp
    rw [ite_eq_right (show m ≠ m+j by omega),ite_eq_left rfl,ite_eq_right hj,mul_zero]
  rw [ite_eq_right (show m ≠ i+j by omega),ite_eq_right he,zero_mul]

end
end PhaseTwo.Ground
