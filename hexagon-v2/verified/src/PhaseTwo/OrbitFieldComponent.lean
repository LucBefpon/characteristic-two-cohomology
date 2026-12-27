import PhaseTwo.GroundScalar
import PhaseTwo.HeightSubspace
import PhaseTwo.OrbitFieldClosures

/-! # The intrinsic cone grading over a possibly finite field -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.ExtensionA204.FaceAndDoubleRees MvPolynomial HeightField
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem component_Q (q : ℕ) (p : G.Q) :
    homogeneousComponent q (G.scalarQ L red.smooth p) =
      G.scalarQ L red.smooth (homogeneousComponent q p) := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | monomial m c =>
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (Ground.scalar_monomial L red.smooth m c)),
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
        (isHomogeneous_monomial (d := m) c rfl))]
    split
    · rfl
    exact (map_zero _).symm

include red in
theorem component_zero (q : ℕ) {p : G.Q} (hp : G.polyD.restrict p = 0) :
    G.polyD.restrict (homogeneousComponent q p) = 0 := by
  let E := AlgebraicClosure K
  obtain ⟨hc,_⟩ := Geometric.reductions (R := E) red
  apply (G.scalarCone_extends E red.smooth).injective
  rw [G.scalarCone_restrict,← component_Q red E,← coneProj_restrict,
      ← G.scalarCone_restrict,hp,map_zero,map_zero]

def component (q : ℕ) : G.Cone →ₗ[K] G.Cone :=
  Submodule.liftQ (G.polyD.equations.radical.restrictScalars K)
    (G.polyD.restrict.toLinearMap.comp (homogeneousComponent q))
    (fun _ hp => component_zero red q (Ideal.Quotient.eq_zero_iff_mem.mpr hp))

theorem component_apply (q : ℕ) (p : G.Q) :
    component red q (G.polyD.restrict p) = G.polyD.restrict (homogeneousComponent q p) := rfl

theorem component_mem (q : ℕ) (y : G.Cone) : component red q y ∈ G.coneDegree q := by
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective y
  exact ⟨_,homogeneousComponent_mem q p,rfl⟩

theorem component_on (q r : ℕ) {y : G.Cone} (hy : y ∈ G.coneDegree r) :
    component red q y = if q = r then y else 0 := by
  obtain ⟨p,hp,rfl⟩ := hy
  change component red q (G.polyD.restrict p) = if q = r then G.polyD.restrict p else 0
  rw [component_apply,homogeneousComponent_of_mem hp]
  split
  · rfl
  exact map_zero _

theorem component_scalar (q : ℕ) (y : G.Cone) :
    component (red.extendField L) q (G.scalarCone L red.smooth y) =
      G.scalarCone L red.smooth (component red q y) := by
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective y
  rw [G.scalarCone_restrict,component_apply,component_Q red L,component_apply,G.scalarCone_restrict]

theorem cone_degree_base (q : ℕ) [IsReduced (L ⊗[K] G.Cone)] :
    extendSpace (G.scalarCone_extends L red.smooth) (G.coneDegree q) =
      (G.extendField L).coneDegree q := by
  apply (G.scalarCone_extends L red.smooth).grade_projection _ _ _ _ (component_scalar red L q)
  · exact component_mem red q
  · intro y hy
    rw [component_on _ q q hy,ite_eq_left rfl]
  intro y hy
  have h := component_mem (red.extendField L) q (G.scalarCone L red.smooth y)
  rwa [component_scalar,component_on red q q hy,ite_eq_left rfl] at h

end
end PhaseTwo.OrbitField
