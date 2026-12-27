import PhaseTwo.ManuscriptEmbeddingField
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Divisors of a normal affine variety

Height one is expressed by the absence of intermediate nonzero primes.
The proof uses the actual local ring and its maximal ideal.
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

def Divisor (P : Ideal R) : Prop :=
  P.IsPrime ∧ P ≠ ⊥ ∧ ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ → Q ≤ P → P ≤ Q

variable [IsDomain R] {P : Ideal R}

theorem local_fractions (P : Ideal R) [P.IsPrime] :
    Fractions (algebraMap R (Localization.AtPrime P)) := by
  let S := Localization.AtPrime P
  refine ⟨IsLocalization.injective S P.primeCompl_le_nonZeroDivisors,fun y => ?_⟩
  obtain ⟨⟨x,s⟩,he⟩ := IsLocalization.surj P.primeCompl y
  exact ⟨s,x,IsLocalization.map_units S s,(mul_comm ..).trans he⟩

variable [IsNoetherianRing R] [IsIntegrallyClosed R]

theorem Divisor.principal (hp : Divisor P) [P.IsPrime] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrincipal := by
  let S := Localization.AtPrime P
  let m := IsLocalRing.maximalIdeal S
  have hnf := IsLocalization.AtPrime.not_isField R hp.2.1 S
  have hn : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  have hm : m ≠ ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf
  have ht : (IsIntegrallyClosed S ∧ ∃! Q : Ideal S, Q ≠ ⊥ ∧ Q.IsPrime) ↔ m.IsPrincipal :=
    (IsDiscreteValuationRing.TFAE S hnf).out 4 5
  refine ht.mp ⟨isIntegrallyClosed_of_isLocalization S _ P.primeCompl_le_nonZeroDivisors,m,⟨hm,inferInstance⟩,?_⟩
  rintro Q ⟨h₀,hq⟩
  have h₁ : Q.under R ≠ ⊥ :=
    (IsLocalization.bot_lt_under_prime P.primeCompl S P.primeCompl_le_nonZeroDivisors Q h₀).ne'
  have h₂ : Q.under R ≤ P :=
    (IsLocalization.AtPrime.orderIsoOfPrime S P ⟨Q,hq⟩).property.2
  apply Localization.AtPrime.eq_maximalIdeal_iff_under_eq.mp
  exact le_antisymm h₂ (hp.2.2 _ (hq.comap _) h₁ h₂)

theorem Divisor.product (hp : Divisor P) (h : FLinear 1 C)
    {z x : R} (hz : z ∈ P) (hx : x ∈ P) : C (z*x) ∈ P := by
  let := hp.1
  let S := Localization.AtPrime P
  let m := IsLocalRing.maximalIdeal S
  let i := algebraMap R S
  have hm (a : R) : i a ∈ m ↔ a ∈ P := IsLocalization.AtPrime.to_map_mem_maximal_iff S P a
  obtain ⟨D,hd,hc⟩ := h.extend (local_fractions P)
  obtain ⟨t,ht⟩ := hp.principal.principal
  have ht' : t ∈ m := by rw [show m = _ from ht]; exact Ideal.subset_span rfl
  have hdiv (a : R) (ha : a ∈ P) : t ∣ i a := by
    have hh := (hm a).mpr ha
    rwa [show m = _ from ht,Ideal.mem_span_singleton] at hh
  obtain ⟨b,hb⟩ := hdiv z hz
  obtain ⟨c,hc'⟩ := hdiv x hx
  apply (hm _).mp
  have he : i (z*x) = t^2*(b*c) := by rw [map_mul,hb,hc',sq,mul_mul_mul_comm]
  rw [show i (C (z*x)) = D (i (z*x)) from (hc _).symm,he,hd.square]
  exact m.mul_mem_right _ ht'

end
end PhaseTwo.ManuscriptEmbedding
