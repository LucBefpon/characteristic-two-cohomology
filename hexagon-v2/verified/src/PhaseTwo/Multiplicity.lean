import PhaseTwo.MultiplicityOrigins
import PhaseTwo.MultiplicityLength

/-!
# Hilbert–Samuel multiplicities at the paired vertices of all orbit closures

Both sequences of lengths of powers of the point ideal reach the
same positive constant under the same order of forward difference.
The multiplicity equality uses the actual lengths through this
characterization. Normality of either closure is unnecessary.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension.IntrinsicOrder PhaseTwo.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def lengthSequence {R : Type} [CommRing R] (m : Ideal R) : Sequence :=
  fun q => (Module.length R (R ⧸ m^q)).toNat

theorem length_sequence {K R : Type} [Field K] [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] {m : Ideal R} (h : Rational K m) :
    lengthSequence m = hilbertSamuel K m := (funext h.hilbert_length).symm

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem group_finite (red : G.Reductive) (x : Null G) :
    Algebra.FiniteType K (GroupCoord red x) :=
  Algebra.FiniteType.of_surjective _ (groupProjection_surj red x)

omit [IsAlgClosed K] in
theorem lie_finite (_red : G.Reductive) (x : Null G) :
    Algebra.FiniteType K (Coord x.property) := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  exact Algebra.FiniteType.of_surjective _ (quotient_surjective x.property)

theorem paired_differences (red : G.Reductive) (x : Null G) :
    ∃ d e, HasMultiplicity K (groupVertex red x) d e ∧ HasMultiplicity K (lieVertex red x) d e := by
  let := coord_domain red x
  let := group_finite red x
  let := lie_finite red x
  exact equal_differences (group_rational red x) (tangentMap red x) (tangentMap_surj red x)
    (tangentMap_zero red x) (tangent_kill red x)

theorem paired_multiplicity (red : G.Reductive) (x : Null G) :
    multiplicity K (groupVertex red x) = multiplicity K (lieVertex red x) := by
  obtain ⟨_,_,h,h'⟩ := paired_differences red x
  exact h.value.trans h'.value.symm

theorem paired_lengths (red : G.Reductive) (x : Null G) :
    ∃ (u : GroupCoord red x →ₐ[K] K) (v : Coord x.property →ₐ[K] K) (d e : ℕ),
      u.comp (groupProjection red x) = G.ε ∧
      v.comp (quotient x.property) = coneEval 0 G.local_rsq_zero ∧
      0 < e ∧ Reaches (lengthSequence (RingHom.ker u)) d e ∧
      Reaches (lengthSequence (RingHom.ker v)) d e := by
  obtain ⟨u,hu,hku⟩ := group_origin red x
  obtain ⟨v,hv,hkv⟩ := lie_origin red x
  obtain ⟨d,e,⟨hp,h⟩,h'⟩ := paired_differences red x
  let := group_finite red x
  let := lie_finite red x
  have hr : Rational K (lieVertex red x) :=
    vertex_rational (group_rational red x) (tangentMap_surj red x)
  refine ⟨u,v,d,e,hu,hv,hp,?_,?_⟩
  · rw [hku,length_sequence (group_rational red x)]
    exact h
  rw [hkv,length_sequence hr]
  exact h'.2

end
end PhaseTwo.Multiplicity
