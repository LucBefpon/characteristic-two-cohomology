import RealizationTarget
import CharTwo.LocalHullNormal
import CharTwo.SymbolIndexReductive

/-! # Normal solvable subgroups over extension fields

Specialize one element and its coefficient algebra at a time. The
specialized subgroup is a quotient of a subgroup of the original one.
Abstract maximality of the positive half is essential here, as closedness
and connectedness have not been assumed on the specialized image.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Hull
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [Field C] [Algebra L C]
  {H : AffineGroup L B} {D : H.Flag} {U : Subgroup (H.Point C)}

theorem specialize_solvable {u : H.Point C} {x : H.Point L} (h : Specializes u x)
    (hu : u ∈ U) (hn : U.Normal) (hs : Group.IsSolvable U) :
    ∃ J : Subgroup (H.Point L), J.Normal ∧ Group.IsSolvable J ∧ x ∈ J := by
  let R := u.eval.range
  let P : H.Point R := ⟨u.eval.rangeRestrict⟩
  have hk : RingHom.ker u.eval.rangeRestrict.toRingHom ≤ RingHom.ker x.eval.toRingHom := by
    intro a ha
    exact h (show u.eval a = 0 from congrArg Subtype.val (show u.eval.rangeRestrict a = 0 from ha))
  let f : R →ₐ[L] L := u.eval.rangeRestrict.liftOfSurjective u.eval.rangeRestrict_surjective x.eval hk
  have hf : Function.Surjective (Point.extend (G := H) f) :=
    fun y => ⟨base R y,by rw [extend_base];rfl⟩
  let V := U.comap (Point.extend R.val)
  have hi : Function.Injective ((Point.extend R.val).subgroupComap U) := by
    intro y z he
    apply Subtype.ext
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun t : U => t.val.eval a) he
  let : Group.IsSolvable V := Group.isSolvable_of_isSolvable_injective hi
  let J := V.map (Point.extend f)
  refine ⟨J,(hn.comap _).map _ hf,Group.isSolvable_of_surjective
    ((Point.extend f).subgroupMap_surjective V),P,show Point.extend R.val P ∈ U from hu,?_⟩
  exact Point.ext (AlgHom.ext (fun a =>
    AlgHom.liftOfSurjective_apply _ u.eval.rangeRestrict_surjective x.eval hk a))

theorem rational_normal_solvable (E : D.Data)
    (hm : ∀ J : Subgroup (H.Point L), Group.IsSolvable J → D.plus ≤ J → J = D.plus)
    {J : Subgroup (H.Point L)} (hn : J.Normal) (hs : Group.IsSolvable J) : J ≤ D.T.τ.range := by
  have hnorm : Hull.Normalizes D.plus J := fun x _ y hy => hn.conj_mem y hy x
  have hle : J ≤ D.plus := by
    have he := hm _ (Realization.normalizedSolvable hnorm D.positive.1.2.2 hs) le_sup_left
    exact (show J ≤ D.plus ⊔ J from le_sup_right).trans he.le
  rw [← D.opposite]
  refine le_inf hle ?_
  obtain ⟨n,h,_⟩ := E.longest
  intro x hx
  have ht := (h _).mp (hle (hn.conj_mem x hx n))
  rwa [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at ht

theorem geometric_normal_solvable [IsAlgClosed L] [Algebra.FiniteType L B] (E : D.Data)
    (hm : ∀ J : Subgroup (H.Point L), Group.IsSolvable J → D.plus ≤ J → J = D.plus)
    (hn : U.Normal) (hs : Group.IsSolvable U) {u : H.Point C} (hu : u ∈ U) :
    InSubgroup D.T.τ.range u := by
  intro a ha
  apply test_specializations
  intro x hx
  obtain ⟨J,hJ,hjs,hjx⟩ := specialize_solvable hx hu hn hs
  exact ha _ (rational_normal_solvable E hm hJ hjs hjx)

#print axioms specialize_solvable
#print axioms geometric_normal_solvable
end PhaseTwo.Manuscript.Forms.Construction
