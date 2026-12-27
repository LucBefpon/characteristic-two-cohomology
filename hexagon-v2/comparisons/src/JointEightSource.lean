import JointEightSpaces
import FrobBridgeOperators

/-! One operator on the original localization sheaf, independent of
both the target and the fraction field used in the marked theorem. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge
open FrobBridge.Space CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 140000

variable {K R A : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    (Q E : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q]
    [IsFractionRing R Q] [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E] (U : Set R)

omit [CharP K 2] in
theorem compare_coord (r : R) :
    openCompare K Q (U := U) ⊤ (openSection K ⊤ r) = openCoord K Q U r :=
  sec_ext fun x => Fractions.toSec_coord _ K Q ⊤ r x

variable (K) in
def fieldChange : RingedMap (openRings K Q U) (openRings K E U) where
  pt := id
  cont := continuous_id
  app W := (openCompare K E (U := U) W).toAlgHom.comp (openCompare K Q (U := U) W).symm.toAlgHom
  natural i s := ((sourceIso K E U).hom ≫ (sourceIso K Q U).inv).natural i s
  localOnGerms W x h s := ((sourceIso K E U).hom ≫ (sourceIso K Q U).inv).localOnGerms W x h s

theorem change_coord (r : R) :
    (fieldChange K Q E U).app ⊤ (openCoord K Q U r) = openCoord K E U r := by
  change openCompare K E (U := U) ⊤ ((openCompare K Q (U := U) ⊤).symm (openCoord K Q U r)) = _
  erw [← compare_coord,AlgEquiv.symm_apply_apply,compare_coord]

omit [CharP K 2] in
private theorem conjugate_linear {B D : Type} [CommRing B] [CommRing D] [Algebra K B]
    [Algebra K D] (e : B ≃ₐ[K] D) (u : D →+ D) (hu : Vertex.FRegular.FLinear 1 u) :
    Vertex.FRegular.FLinear 1 (e.symm.toAlgHom.toAddMonoidHom.comp
      (u.comp e.toAlgHom.toAddMonoidHom)) := by
  intro a b
  change e.symm (u (e (a ^ (2^1) * b))) = a * e.symm (u (e b))
  rw [map_mul,map_pow,hu,map_mul,AlgEquiv.symm_apply_apply]

def localOperator (σ : Operator (openRings K Q U) 1) :
    (absoluteSpace (openSpec K (zariski U))).FromFrob :=
  ofSections _ (fun W => (openCompare K Q (U := U) W).symm.toAlgHom.toAddMonoidHom.comp
      ((σ.app W).comp (openCompare K Q (U := U) W).toAlgHom.toAddMonoidHom))
    (by
      intro W V l s
      exact ((sourceIso K Q U).inv.natural l (σ.app W (openCompare K Q (U := U) W s))).trans
        (congrArg (openCompare K Q (U := U) V).symm (σ.natural l (openCompare K Q (U := U) W s))))
    (fun W => conjugate_linear (openCompare K Q (U := U) W) (σ.app W) (σ.linear W))

theorem local_along (σ : Operator (openRings K Q U) 1) :
    Along (sourceIso K Q U).hom (sourceEquiv σ) (localOperator Q U σ) :=
  (along_iff _ _ _).mpr fun W _ => (openCompare K Q (U := U) W).apply_symm_apply _

variable [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {red : G.Reductive} {B : G.Flag} {d : B.Data} {X : G.AlgebraAction R}
    {j : R →ₐ[K] A} {C : R →+ R} {H : Further X} (m : SourceAndTargets red d X j C H)

theorem change_along :
    let W := charts j
    Along ((sourceIso K E W).hom ≫ (sourceIso K Q W).inv)
      (sourceEquiv (onSource m E)) (sourceEquiv (onSource m Q)) := by
  intro W
  let := m.choose
  apply (along_iff _ _ _).mpr
  apply coordinate_pull (fieldChange K Q E W) (ψ := onSource m Q) (σ := onSource m E)
  intro r
  rw [onSource_coords,change_coord,change_coord]
  exact (onSource_coords m E r).symm

def marked : (absoluteSpace (openSpec K (zariski (charts j)))).FromFrob :=
  letI := m.choose
  localOperator (FractionRing R) (charts j) (onSource m (FractionRing R))

theorem marked_along :
    Along (sourceIso K Q (charts j)).hom (sourceEquiv (onSource m Q)) (marked m) := by
  let := m.choose
  have e := (change_along (FractionRing R) Q m).comp
    (local_along (FractionRing R) (charts j) (onSource m (FractionRing R)))
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id] at e
  exact e

#print axioms conjugate_linear
#print axioms change_along
#print axioms marked
#print axioms marked_along
end JointEight
end
