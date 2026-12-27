import PhaseTwo.ManuscriptLateSpCycles
import CharTwo.DerivedEvaluation

/-! # Proposition 12.1, graded presentation of H for all symplectic groups

Use the cycle formula in Theorem A to compare the explicit Ext classes
with the principal-minor presentation of the invariant subring.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Symplectic (value lieIdeal symmetricIdeal)
open Minors (RankRing proj)
open Pf (ordinary)
attribute [local instance] finite
variable [CharP K 2] [Algebra K R]
open MvPolynomial
open Pf (Polys pointP pointV)
variable (K n)

def cycles : Polys K n →ₐ[K] (group K n).polyD.cycles :=
  (Pf.evaluation K (pointP (QZ K n)) (pointV (QZ K n) false)).codRestrict _ (by
    intro p
    let D := (group K n).polyD.cycles
    induction p using MvPolynomial.induction_on with
    | C c => rw [C_eq_algebraMap,AlgHom.commutes]; exact D.algebraMap_mem c
    | add a b ha hb => rw [map_add]; exact D.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      apply D.mul_mem ha
      rw [Pf.evaluation,aeval_X]
      cases i with
      | vec i => exact QZ_diag K n i
      | mat i j _ => exact point_cycle K n i j)

def cohomology : Polys K n →ₐ[K] (group K n).FirstExt :=
  let G := group K n
  G.extComparison.symm.toAlgHom.comp (G.polyD.cls.comp (cycles K n))

theorem evaluation_formula (p : Polys K n) :
    ((reductive K n).extEvaluation (cohomology K n p)).val =
      coneIso K n (Pf.principalMap K n n false p) := by
  let G := group K n
  have he : G.polyD.restrict.comp (Pf.evaluation K (pointP (QZ K n)) (pointV (QZ K n) false)) =
      (coordinatesZ K n).comp (Pf.principalMap K n n false) := by
    rw [Pf.principalMap,Pf.eval_comp,Pf.eval_comp,Pf.point_map,Pf.point_map,Pf.vector_point_map,
      Pf.vector_point_map,QZ_map,coordinatesZ_map]
  exact ((reductive K n).extEvaluation_cycle (cycles K n p)).trans (DFunLike.congr_fun he p)

theorem cohomology_kernel :
    RingHom.ker (cohomology K n).toRingHom = Pf.presentation K n := by
  rw [← Pf.full_kernel]
  ext x
  change cohomology K n x = 0 ↔ Pf.principalMap K n n false x = 0
  let h := (reductive K n).extEvaluation
  rw [← h.injective.eq_iff,map_zero,Subtype.ext_iff]
  change ((reductive K n).extEvaluation (cohomology K n x)).val = 0 ↔ _
  rw [evaluation_formula]
  exact map_eq_zero_iff _ (coneIso K n).injective

theorem cohomology_surjective : Function.Surjective (cohomology K n) := by
  intro x
  let y := (reductive K n).extEvaluation x
  obtain ⟨z,hz⟩ := (coneIso K n).surjective y.val
  have hm : z ∈ (Pf.principalMap K n n false).range := by
    rw [Pf.principal_range,coneZ_fixed]
    change coneIso K n z ∈ _
    rw [hz]
    exact y.property
  obtain ⟨p,hp⟩ := hm
  refine ⟨p,(reductive K n).extEvaluation.injective (Subtype.ext ?_)⟩
  change Pf.principalMap K n n false p = z at hp
  rw [evaluation_formula,hp,hz]

def genDegree : SpVar n → ℕ
  | .vec _ => 1
  | .mat _ _ _ => 2

theorem cohomology_degree (a : SpVar n) :
    cohomology K n (X a) ∈ (group K n).FirstExtq (genDegree n a) := by
  rw [← (reductive K n).extEvaluation_degree]
  refine ⟨(cycles K n (X a)).val,(mem_homogeneousSubmodule _ _).mpr ?_,
    ((reductive K n).extEvaluation_cycle _).symm⟩
  change (Pf.evaluation K (pointP (QZ K n)) (pointV (QZ K n) false) (X a)).IsHomogeneous _
  rw [Pf.evaluation,aeval_X]
  cases a with
  | vec i => exact QZ_hom K n i i
  | mat i j _ =>
    change (QZ K n i j ^ 2 + QZ K n i i * QZ K n j j).IsHomogeneous 2
    rw [pow_two]
    exact ((QZ_hom K n i j).mul (QZ_hom K n i j)).add
      ((QZ_hom K n i i).mul (QZ_hom K n j j))

theorem presentation :
    Function.Surjective (cohomology K n) ∧
    RingHom.ker (cohomology K n).toRingHom = Pf.presentation K n ∧
    ∀ a, cohomology K n (X a) ∈ (group K n).FirstExtq (genDegree n a) :=
  ⟨cohomology_surjective K n,cohomology_kernel K n,cohomology_degree K n⟩

end
end PhaseTwo.ManuscriptLate.Sp
