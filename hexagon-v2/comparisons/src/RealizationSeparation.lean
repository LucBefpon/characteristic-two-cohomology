import RealizationDetection
import RealizationOperators

/-! # Simple rational representations separate all points

The torus acts on highest lines by every dominant lattice character.
Pairs of dominant characters recover each coordinate of the full torus,
including its central directions.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

def invisible (H : AffineGroup L B) : Subgroup (H.Point L) where
  carrier := {x | ∀ (M : Type) [AddCommGroup M] [Module L M] [Nontrivial M]
    (V : H.Representation M), SimpleAction V.onPoints → V.onPoints x = 1}
  one_mem' := fun _ _ _ _ V _ => map_one V.onPoints
  mul_mem' := by
    intro x y hx hy M _ _ _ V h
    rw [map_mul,hx M V h,hy M V h,one_mul]
  inv_mem' := by
    intro x hx M _ _ _ V h
    have he := map_mul V.onPoints x⁻¹ x
    rwa [inv_mul_cancel,map_one,hx M V h,mul_one,eq_comm] at he

theorem invisible_normal : (invisible H).Normal := by
  constructor
  intro x hx y M _ _ _ V h
  rw [map_mul,map_mul,hx M V h,mul_one,← map_mul,mul_inv_cancel,map_one]

theorem invisible_closed : H.Closed (invisible H : Set (H.Point L)) := by
  intro x hx
  by_contra hn
  apply hx
  intro M _ _ _ V h
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff L _).mp
  intro f
  by_contra he
  apply hn
  let b := V.coeff f v - algebraMap L B (f v)
  have hb (u : H.Point L) : u.eval b = f (V.onPoints u v - v) := by
    unfold b
    rw [map_sub,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,
      ← H.regular_apply,V.regular_coeff]
  refine ⟨fun u => u.eval b,⟨1,fun _ => b,fun _ => 1,fun u => by simp⟩,
    ?_,fun u hu => ?_⟩
  · change x.eval b ≠ 0
    rw [hb];exact he
  change u.eval b = 0
  rw [hb,hu M V h,one_apply_eq_self,sub_self,map_zero]

variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B] (g : Geometry E)
include g

theorem simple_kernel : invisible H = ⊥ := by
  refine normal_detected g invisible_normal invisible_closed ?_
  intro t ht
  have hh (a : D.P) (ha : E.Dominant a) : character a t = 1 := by
    obtain ⟨M,_,_,_,V,v,hv,hs⟩ := g.irreducible ha
    let := nontrivial_of_ne v 0 hv.nonzero
    have he := (E.eig_iff V).mp hv.weight t
    rw [ht M V hs,one_apply_eq_self] at he
    exact Units.ext (smul_left_injective L hv.nonzero (he.symm.trans (one_smul L v).symm))
  funext i
  obtain ⟨a,ha,hb⟩ := Construction.dominantPair g.support.signed (unitVector i)
  have he := hh _ hb
  rwa [character_add,hh _ ha,one_mul,character_unit] at he

theorem simple_separates {x y : H.Point L}
    (he : ∀ (M : Type) [AddCommGroup M] [Module L M] [Nontrivial M] (V : H.Representation M),
      SimpleAction V.onPoints → ∀ (f : Module.Dual L M) (v : M),
        x.eval (V.coeff f v) = y.eval (V.coeff f v)) : x = y := by
  have hm : y⁻¹*x ∈ invisible H := by
    intro M _ _ _ V hs
    have h : V.onPoints x = V.onPoints y := by
      apply LinearMap.ext
      intro v
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff L _).mp
      intro f
      rw [map_sub,← V.regular_coeff,← V.regular_coeff]
      exact sub_eq_zero.mpr (he M V hs f v)
    rw [map_mul,h,← map_mul,inv_mul_cancel,map_one]
  rw [simple_kernel g,Subgroup.mem_bot,inv_mul_eq_one] at hm
  exact hm.symm

#print axioms simple_kernel
#print axioms simple_separates
end PhaseTwo.Manuscript.Forms.Comparison
