import PhaseTwo.OrbitFieldStabilizerModel
import PhaseTwo.OrbitFieldSplitReduced

/-! # The reduced stabilizers are integral after reduction over every extension -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
variable {L : Type} [Field L] [Algebra K L] [CharP L 2]

omit [CharP L 2] in
theorem radical_pull (I : Ideal A) :
    ((I.map (Scalar.incl K L A)).radical.comap (Scalar.incl K L A)) = I.radical := by
  rw [Ideal.comap_radical]
  exact congrArg Ideal.radical (Ideal.ext fun _ => (Scalar.Extends.original K L A).map_mem_iff)

omit [CharP L 2] in
theorem radical_base (I : Ideal A) :
    (I.radical.map (Scalar.incl K L A)).radical = (I.map (Scalar.incl K L A)).radical :=
  le_antisymm (Ideal.radical_le_radical_iff.mpr (Ideal.map_radical_le _))
    (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))

omit [CharP L 2] in
theorem prime_descend {I : Ideal A} (h : (I.map (Scalar.incl K L A)).radical.IsPrime) :
    I.radical.IsPrime := by
  rw [← radical_pull (K := K) (L := L)]
  exact Ideal.IsPrime.comap _

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

theorem cone_prime (p : Null G) : (LieStab red p).ideal.radical.IsPrime := by
  let E := AlgebraicClosure K
  apply prime_descend (K := K) (L := E)
  rw [lie_ideal]
  exact Rep.cone_stabilizer_prime (red.extendField E) (extendNull red E p).property

theorem group_prime (q : Invol G) : (GroupStab red q).ideal.radical.IsPrime := by
  let E := AlgebraicClosure K
  apply prime_descend (K := K) (L := E)
  rw [group_ideal]
  exact Rep.involution_stabilizer_prime (red.extendField E) (extendGroup E q).property

theorem cone_after (p : Null G) :
    ((LieStab red p).ideal.radical.map (Scalar.incl K L A)).radical.IsPrime := by
  rw [radical_base,lie_ideal]
  exact cone_prime _ _

theorem group_after (q : Invol G) :
    ((GroupStab red q).ideal.radical.map (Scalar.incl K L A)).radical.IsPrime := by
  rw [radical_base,group_ideal]
  exact group_prime _ _

theorem cone_separable [Algebra.IsSeparable K L] (p : Null G) :
    (LieStab red p).ideal.radical.map (Scalar.incl K L A) =
      (LieStab (red.extendField L) (extendNull red L p)).ideal.radical := by
  rw [(OrbitFieldSplit.square_independent K L).map_radical (Scalar.Extends.original K L A),lie_ideal]

theorem group_separable [Algebra.IsSeparable K L] (q : Invol G) :
    (GroupStab red q).ideal.radical.map (Scalar.incl K L A) =
      (GroupStab (red.extendField L) (extendGroup L q)).ideal.radical := by
  rw [(OrbitFieldSplit.square_independent K L).map_radical (Scalar.Extends.original K L A),group_ideal]

theorem paired_reductions {p : Null G} {q : Invol G} (hp : Pair red p q) :
    (LieStab red p).ideal.radical = (GroupStab red q).ideal.radical ∧
    (LieStab red p).ideal.radical.IsPrime ∧
    ∀ (E : Type) [Field E] [Algebra K E] [CharP E 2],
      (LieStab (red.extendField E) (extendNull red E p)).ideal.radical =
        (GroupStab (red.extendField E) (extendGroup E q)).ideal.radical ∧
      ((GroupStab red q).ideal.radical.map (Scalar.incl K E A)).radical.IsPrime := by
  refine ⟨same_radical red hp,cone_prime red p,fun E _ _ _ => ⟨?_,group_after red q⟩⟩
  exact same_radical _ ((pair_extend E red _ _).mpr hp)

end
end PhaseTwo.OrbitFieldStabilizer

