import PhaseTwo.ManuscriptEmbeddingField
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Local rings of affine charts inside the common rational function field
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [Algebra R E] {T : Subalgebra K E} {I : Ideal T} {P : Ideal R}

/-- The subalgebra T of the common field with marked ideal I is exactly
the local ring of R at P with its closed point. -/
def Stalk (P : Ideal R) (T : Subalgebra K E) (I : Ideal T) : Prop :=
  ∃ (_ : P.IsPrime) (_ : Algebra R T) (_ : IsScalarTower R T E) (_ : IsLocalization.AtPrime T P)
    (_ : IsLocalRing T), I = IsLocalRing.maximalIdeal T

omit [Algebra K R] in
theorem Stalk.prime (h : Stalk P T I) : P.IsPrime := h.choose

omit [Algebra K R] in
theorem Stalk.unit (h : Stalk P T I) (a : T) (ha : a ∉ I) : IsUnit a := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  exact IsLocalRing.notMem_maximalIdeal.mp ha

omit [Algebra K R] in
theorem Stalk.base (h : Stalk P T I) (a : R) :
    ∃ ha : algebraMap R E a ∈ T, (⟨algebraMap R E a,ha⟩ : T) ∈ I ↔ a ∈ P := by
  obtain ⟨hp,al,st,loc,l,rfl⟩ := h
  rw [IsScalarTower.algebraMap_apply R T E]
  exact ⟨(algebraMap R T a).property,IsLocalization.AtPrime.to_map_mem_maximal_iff T P a⟩

omit [Algebra K R] in
theorem Stalk.present (h : Stalk P T I) {x : E} (hx : x ∈ T) :
    ∃ b a : R, b ∉ P ∧ x * algebraMap R E b = algebraMap R E a := by
  obtain ⟨hp,al,st,loc,l,rfl⟩ := h
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj P.primeCompl (⟨x,hx⟩ : T)
  refine ⟨b,a,b.property,?_⟩
  rw [IsScalarTower.algebraMap_apply R T E,IsScalarTower.algebraMap_apply R T E]
  exact congrArg Subtype.val hab

omit [Algebra K R] in
theorem Stalk.satisfies (h : Stalk P T I) {b a : R} {x : E} (hb : b ∉ P)
    (he : x * algebraMap R E b = algebraMap R E a) :
    ∃ hx : x ∈ T, (⟨x,hx⟩ : T) ∈ I ↔ a ∈ P := by
  obtain ⟨ha,ha'⟩ := h.base a
  obtain ⟨h₀,h₀'⟩ := h.base b
  let u : T := ⟨_,h₀⟩
  obtain ⟨c,hc⟩ := (h.unit u (mt h₀'.mp hb)).exists_right_inv
  have hxc : (algebraMap R E a)*c = x := by
    rw [←he,mul_assoc,show algebraMap R E b * (c : E) = 1 from congrArg Subtype.val hc,mul_one]
  let t : T := ⟨_,ha⟩
  have hx : x ∈ T := hxc ▸ T.mul_mem ha c.property
  refine ⟨hx,fun hi => ha'.mp ?_,fun hi => ?_⟩
  · have he' : (⟨x,hx⟩ : T) * u = t := Subtype.ext he
    change t ∈ I
    rw [←he']
    exact I.mul_mem_right u hi
  have he' : t*c = (⟨x,hx⟩ : T) := Subtype.ext hxc
  exact he' ▸ I.mul_mem_right c (ha'.mpr hi)

omit [Algebra K R] in
theorem Stalk.normal [IsDomain R] [IsFractionRing R E] [IsIntegrallyClosed R]
    (h : Stalk P T I) (x : E) (hx : IsIntegral T x) : x ∈ T := by
  obtain ⟨hp,al,st,loc,l,rfl⟩ := h
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl T E
  have hn := isIntegrallyClosed_of_isLocalization T _ P.primeCompl_le_nonZeroDivisors
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff E).mp hn hx
  rw [←ha]
  exact a.property

end
end PhaseTwo.ManuscriptEmbedding
