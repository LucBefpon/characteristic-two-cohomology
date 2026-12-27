import PhaseTwo.UpperFieldSplit
import PhaseTwo.UpperFieldOrder

/-! # The actual scalar-extended homogeneous pieces on highest vectors -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {L S : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2]
    [Algebra.FiniteType K A] [CommRing S] [Algebra L S]
    {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}

open Lattice AddMonoidAlgebra
variable [IsAlgClosed L] {d : F.Data} (p : Geometric X Y e) (u : Upper v F)
    (a : d.UpperIso p.ordinary)

open HeightField

theorem model_space (P : Submodule K R) (x : (v.scalarExtension L).invariants p.action) :
    model p u a x ∈ extendSpace (form_extends p u a)
      (P.comap (v.invariants X).val.toLinearMap) ↔ x.val ∈ extendSpace p.scalar P := by
  rw [mem_extendSpace,mem_extendSpace]
  apply forall_congr'
  intro b
  let f := (v.invariants X).val.toLinearMap
  let t := ((v.scalarExtension L).invariants p.action).val.toLinearMap
  let g := t.comp (model p u a).symm.toLinearMap
  have he (z : v.invariants X) : g (form p u a z) = e (f z) := by
    change ((model p u a).symm (model p u a (restrict p.scalar p.coaction v z))).val = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  have gx : g (model p u a x) = x.val := by
    change ((model p u a).symm (model p u a x)).val = _
    rw [AlgEquiv.symm_apply_apply]
  rw [Submodule.mem_comap,HeightGraded.part_linear (form_extends p u a) p.scalar f g he,
    gx]

open CharTwo.Extension.ConstantRees

omit [IsAlgClosed L] in
theorem extend_tail (red : G.Reductive) (L : Type) [Field L] [Algebra K L] [CharP L 2] (q : ℕ) :
    extendSpace (G.scalarExt_extends L) (extTail G q) = extTail (G.extendField L) q := by
  ext z
  rw [mem_extendSpace,← (splitting_spec (red.extendField L)).mem_F_iff,
    ← G.scalarT_F L,(G.scalarT_extends L).mem_map]
  apply forall_congr'
  intro b
  rw [← (splitting_spec red).mem_F_iff]
  have he := HeightGraded.part_linear (G.scalarExt_extends L) (G.scalarT_extends L)
    (splitting red).toLinearMap (splitting (red.extendField L)).toLinearMap
    (splitting_scalar red L) b z
  exact Iff.of_eq (congrArg (· ∈ G.F q) he)

end PhaseTwo.UpperField
