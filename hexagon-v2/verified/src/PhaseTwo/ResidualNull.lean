import PhaseTwo.ResidualTangent
import PhaseTwo.RepLie

/-!
# Lifting square-zero vectors across the central torus quotient

An arbitrary lift has square in the torus Lie algebra. Restricted
squaring on that Lie algebra is bijective over an algebraically closed
field. Subtracting the unique correction gives a square-zero lift.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [CharP K 2] [IsAlgClosed K] {r : ℕ} {T : G.Torus r} {θ : G.Hom G}

open CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Rep

theorem toral_root (T : G.Torus r) (x : G.lie) (hx : x ∈ subgroupLie T.τ.range) :
    ∃ z ∈ subgroupLie T.τ.range, G.rsq z = x := by
  let b := Pi.basisFun ℤ (Fin r)
  let f := T.cocharacter_frame b
  choose c hc using fun i => IsAlgClosed.exists_pow_nat_eq (T.dChar (Lattice.dualChar b i) x)
    (by decide : 0 < 2)
  let z := ∑ i, c i • T.cocharacterTangent (b i)
  have hz : z ∈ subgroupLie T.τ.range :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (f.toral i)
  refine ⟨z,hz,?_⟩
  rw [← f.sum (T.tangent_sq hz),← f.sum hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.dChar_sq hz,show T.dChar (Lattice.dualChar b i) z = c i from f.coordinate c i,hc]

variable [Algebra.FiniteType K A]

omit [IsAlgClosed K] in
theorem ad_zero (hs : G.separating) (hc : T.τ.range ≤ Subgroup.center (G.Point K))
    (z : G.lie) (hz : z ∈ subgroupLie T.τ.range) (x : G.lie) : G.model.ad z x = 0 := by
  have hw : T.Weight 0 x := by
    intro t
    rw [Lattice.character_zero,Units.val_one,one_smul]
    have h : x ∈ subgroupLie (Subgroup.centralizer (T.τ.range : Set (G.Point K))) := by
      intro a ha
      rw [show a = 0 from hs fun g => (ha g (Subgroup.mem_centralizer_iff.mpr
        fun _ hm => (Subgroup.mem_center_iff.mp (hc hm) g).symm)).trans (map_zero _).symm,map_zero]
    exact centralizer_ad h (show T.τ t ∈ T.τ.range from ⟨t,rfl⟩)
  rw [T.tangent_ad hz hw,T.dChar_zero hz,zero_smul]

theorem null_lift (hs : G.separating) (hc : T.τ.range ≤ Subgroup.center (G.Point K))
    [Algebra.FiniteType K (G.rightInvariants T.τ.range)] :
    Function.Bijective (lieImage (projection hs hc)) := by
  let q := projection hs hc
  let Q := quotientGroup hs hc
  have hk : q.tangent.ker = subgroupLie T.τ.range := tangent_kernel hs hc
  have hadd (z : G.lie) (hz : z ∈ subgroupLie T.τ.range) (x : G.lie) :
      G.rsq (z+x) = G.rsq z + G.rsq x := by
    rw [← G.model_rsq,G.model.squareMap_add,G.model_rsq,G.model_rsq,ad_zero hs hc z hz,add_zero]
  constructor
  · intro x y e
    have hz : x.val - y.val ∈ subgroupLie T.τ.range := by
      rw [← hk,LinearMap.mem_ker,map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val e)
    have hx := hadd _ hz y.val
    rw [sub_add_cancel,x.property,y.property,add_zero] at hx
    exact Subtype.ext (sub_eq_zero.mp (T.tangent_sq_zero hz hx.symm))
  intro y
  obtain ⟨x,hx⟩ := tangent_surjective hs hc y.val
  have hx' : G.rsq x ∈ subgroupLie T.τ.range := by
    rw [← hk,LinearMap.mem_ker]
    exact (q.tangent_sq x).trans ((congrArg Q.rsq hx).trans y.property)
  obtain ⟨z,hz,he⟩ := toral_root T _ hx'
  have hz' := LinearMap.mem_ker.mp (hk.symm ▸ hz : z ∈ q.tangent.ker)
  refine ⟨⟨z+x,by rw [hadd _ hz,he]; exact (show G.rsq x + G.rsq x = 0 by
    simpa only [add_smul,one_smul,zero_smul] using congrArg (fun a : K => a • G.rsq x)
      (CharTwo.add_self_eq_zero (1 : K)))⟩,Subtype.ext ?_⟩
  change q.tangent (z+x) = y.val
  rw [map_add,hz',zero_add]
  exact hx

end
end PhaseTwo.Residual
