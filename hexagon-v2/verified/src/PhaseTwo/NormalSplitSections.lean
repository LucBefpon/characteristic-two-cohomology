import PhaseTwo.NormalSplitFactor
import PhaseTwo.ABDimensionLinear
import LeviCheck.Strict

/-! # The scalar extension of the induced sections occurring in a layer -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

open HeightField
section
variable [Infinite L]

def sections (d : F.Data) (a : F.P) : L ⊗[K] induced d a →ₗ[L] d.nabla a :=
  ((G.extendField L).regular.toLinearMap.comp
    ((induced d a).subtype.baseChange L)).codRestrict _ fun x => by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact (d.nabla a).add_mem hx hy
    | tmul c x =>
      rw [LinearMap.comp_apply,LinearMap.baseChange_tmul,← Scalar.smul_one,map_smul]
      exact (d.nabla a).smul_mem c x.property

theorem sections_one (d : F.Data) (a : F.P) (x : induced d a) :
    (sections d a ((1 : L) ⊗ₜ[K] x)).val = evaluate G L x.val := rfl

theorem sections_injective (sep : (G.extendField L).separating) (d : F.Data) (a : F.P) :
    Function.Injective (sections d a) := by
  intro x y h
  apply ABDimension.injective_subtype L (induced d a)
  apply sep
  exact fun g => congrFun (congrArg Subtype.val h) g

end

variable [CharP K 2] [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    {red : G.Reductive} {m : ℤ}
open HeightField

variable {hb}

theorem Level.sections_onto (q : Level red X Y d m hb) (i : q.labels) :
    Function.Surjective (sections d i.val.val) := by
  intro z
  obtain ⟨x,hx,he⟩ := q.lift_section i q.labels i.property z
  rw [q.block.part_full,← height_space hb q.coaction d red,mem_extendSpace] at hx
  obtain ⟨s,hs⟩ := hb.expand x
  let v (j : Scalar.Idx K L) : induced d i.val.val :=
    ⟨_,q.map_mem i (hx ((Scalar.basis K L).coord j))⟩
  refine ⟨∑ j ∈ s, Scalar.basis K L j • ((1 : L) ⊗ₜ[K] v j),Subtype.ext ?_⟩
  rw [← he,← hs,map_sum,map_sum,map_sum,Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,map_smul,NormalField.change_apply]
  rfl

omit [CharP K 2] in
include red in
theorem sections_size (d : F.Data) (a : F.P) (h : Function.Surjective (sections d a)) :
    Module.Finite K (induced d a) ∧ Module.finrank K (induced d a) = Module.finrank L (d.nabla a) := by
  let r := red.extendField L
  let q := d.orderSectionData r
  let := induced_finite q.big (q.parameters.contracts q.positive) q.representative
    (q.opposes.reverses q.representative) a
  let e := LinearEquiv.ofBijective (sections d a)
    ⟨sections_injective ((G.extendField L).separating_of_smooth r.smooth) _ _,h⟩
  exact ⟨ABDimension.descend_finite e,ABDimension.finrank_scalar e⟩

end PhaseTwo.NormalSplit
