import RealizationTangent
import RealizationMatrixRoot

/-! # Passing the normalizer condition to all points and to the Lie algebra -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M] [Module.Finite L M]

namespace MatrixHull
variable (U : Subgroup (Module.End L M)ˣ)

theorem conjugateCoefficient (Y : Module.End L M) (f : Module.Dual L (Module.End L M)) :
    ∃ a : Coord U, (∀ g : (group U).Point L, g.eval a = f (conj (onPoints U g) Y)) ∧
      ∀ v : (group U).lie, v.val.lin a = f (br (tangent U v) Y) := by
  let b := Module.finBasis L (Module.End L M)
  let l i := f.comp (LinearMap.mulLeft L (b i * Y))
  have he (X Z : Module.End L M) : ∑ i, b.coord i X * l i Z = f (X*Y*Z) := by
    conv_rhs => rw [← b.sum_repr X,Finset.sum_mul,Finset.sum_mul,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc,smul_mul_assoc,map_smul];rfl
  refine ⟨∑ i, entry U true (b.coord i) * entry U false (l i),?_,?_⟩
  · intro g
    rw [map_sum,conj_apply,← he]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul,entry_eval,entry_inv]
  intro v
  have ha := he (tangent U v) 1
  have hb := he 1 (tangent U v)
  rw [mul_one] at ha
  rw [one_mul] at hb
  rw [map_sum,br_eq,map_sub,← ha,← hb,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [v.property,tangent_false,← tangent_apply]
  change b.coord i 1 * -l i (tangent U v) + l i 1 * b.coord i (tangent U v) = _
  ring

theorem normalizes (W : Submodule L (Module.End L M)) (Y : Module.End L M)
    (h : ∀ u ∈ U, conj u Y ∈ W) :
    (∀ g : (group U).Point L, conj (onPoints U g) Y ∈ W) ∧
      (∀ v : (group U).lie, br (tangent U v) Y ∈ W) := by
  have hz (f : Module.Dual L (Module.End L M)) (hk : Submodule.map f W = ⊥) :
      (∀ g : (group U).Point L, f (conj (onPoints U g) Y) = 0) ∧
      (∀ v : (group U).lie, f (br (tangent U v) Y) = 0) := by
    obtain ⟨a,ha,hb⟩ := conjugateCoefficient U Y f
    have h0 : a = 0 := by
      apply tests U
      intro u
      change (point U u).eval a = (point U u).eval 0
      rw [ha,on_point,map_zero]
      have hm : f (conj u.val Y) ∈ Submodule.map f W := ⟨_,h u.val u.property,rfl⟩
      rwa [hk,Submodule.mem_bot] at hm
    subst a
    exact ⟨fun g => (ha g).symm.trans (map_zero _),fun v => (hb v).symm.trans (map_zero _)⟩
  constructor
  · intro g
    by_contra hn
    obtain ⟨f,hf,hk⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    exact hf (hz f hk |>.1 g)
  intro v
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  exact hf (hz f hk |>.2 v)
end MatrixHull

namespace Operators
open MatrixHull
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} [CharZero L] (S : Operators d L M)
  {X : Module.End L M} {a : F.P}

abbrev algebraic := MatrixHull.group S.group

theorem all_stable (g : S.algebraic.Point L) (hx : X ∈ S.space) :
    conj (onPoints S.group g) X ∈ S.space :=
  (normalizes S.group S.space X (fun _ h => S.stable h hx)).1 g

theorem tangent_mem {v : S.algebraic.lie} (ha : a ≠ 0) (hw : S.Shift a (tangent S.group v)) :
    tangent S.group v ∈ S.space := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have ht : (a i : L) ≠ 0 := by exact_mod_cast (show a i ≠ 0 from hi)
  have hc := S.cartan_le (S.H_mem (unitVector i))
  have h := (normalizes S.group S.space _ (fun _ h => S.stable h hc)).2 v
  rw [br_skew,hw.toral,pair_unit] at h
  simpa only [inv_smul_smul₀ ht,neg_neg] using
    S.space.smul_mem (a i : L)⁻¹ (S.space.neg_mem h)

#print axioms MatrixHull.conjugateCoefficient
#print axioms all_stable
#print axioms tangent_mem
end Operators
end PhaseTwo.Manuscript.Forms.Construction
