import ProjBridgeCone

/-! The closed projective locus of the homogeneous prime ideal of x.
Each chart maps in by evaluation at its own residue domain. -/
noncomputable section
namespace ProjBridge.Coordinates
open MvPolynomial PrimeSpectrum
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {T : ι → Subalgebra K E}
    (p : Coordinates T)

def homogeneousIdeal : Ideal (MvPolynomial ι K) := (Cone.prime K p.x).asIdeal

theorem homogeneous : p.homogeneousIdeal.IsHomogeneous (homogeneousSubmodule ι K) :=
  Cone.homogeneous p.x

theorem prime : p.homogeneousIdeal.IsPrime := (Cone.prime K p.x).isPrime

theorem equation_iff {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    f ∈ p.homogeneousIdeal ↔ aeval p.x f = 0 := Cone.prime_mem p.x hf

def closedSet : Set (ProjectiveSpace ι K) := {q | p.homogeneousIdeal ≤ q.val.asIdeal}

theorem closed : IsClosed p.closedSet :=
  (isClosed_zeroLocus (p.homogeneousIdeal : Set (MvPolynomial ι K))).preimage continuous_subtype_val

abbrev Model := ↥p.closedSet

theorem point_ext {q r : p.Model}
    (test : ∀ (n : ℕ) (f : MvPolynomial ι K), f.IsHomogeneous n →
      (f ∈ q.val.val.asIdeal ↔ f ∈ r.val.val.asIdeal)) : q = r := by
  apply Subtype.ext
  apply Subtype.ext
  apply PrimeSpectrum.ext
  exact le_antisymm (homogeneous_le q.val.property.1 (fun n f h => (test n f h).mp))
    (homogeneous_le r.val.property.1 (fun n f h => (test n f h).mpr))

theorem lift_homogeneous (i : ι) (b : T i) :
    ∃ (n : ℕ) (f : MvPolynomial ι K), f.IsHomogeneous n ∧ p.chartMap i f = b := by
  obtain ⟨f,rfl⟩ := p.chart_surj i b
  obtain ⟨n,g,hg,he⟩ := homogenize i f
  exact ⟨n,g,hg,(he _ (p.chartMap i).toRingHom (p.chart_omitted i)).symm⟩

variable (i : ι) (r : PrimeSpectrum (T i))

def values (j : ι) : T i ⧸ r.asIdeal :=
  Ideal.Quotient.mkₐ K r.asIdeal (p.ratioElem i j)

theorem values_mem {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    f ∈ (Cone.prime K (p.values i r)).asIdeal ↔ p.chartMap i f ∈ r.asIdeal := by
  rw [Cone.prime_mem _ hf,← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.of_eq (congrArg (· = 0)
    (comp_aeval_apply (p.ratioElem i) (Ideal.Quotient.mkₐ K r.asIdeal) f).symm)

def fromChart : p.Model :=
  ⟨⟨Cone.prime K (p.values i r),Cone.homogeneous _,i,by
    rw [p.values_mem i r (isHomogeneous_X K i),p.chart_omitted]
    exact r.isPrime.one_notMem⟩,by
    change p.homogeneousIdeal ≤ (Cone.prime K (p.values i r)).asIdeal
    apply homogeneous_le p.homogeneous
    intro n f hf h
    rw [p.values_mem i r hf,(p.chart_vanish i hf).mpr ((p.equation_iff hf).mp h)]
    exact r.asIdeal.zero_mem⟩

theorem fromChart_mem {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    f ∈ (p.fromChart i r).val.val.asIdeal ↔ p.chartMap i f ∈ r.asIdeal := p.values_mem i r hf

theorem fromChart_X (j : ι) :
    X j ∈ (p.fromChart i r).val.val.asIdeal ↔ p.ratioElem i j ∈ r.asIdeal := by
  rw [p.fromChart_mem i r (isHomogeneous_X K j),chartMap,aeval_X]

theorem fromChart_injective : Function.Injective (p.fromChart i) := by
  intro q r he
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro b
  obtain ⟨n,f,hf,rfl⟩ := p.lift_homogeneous i b
  rw [← p.fromChart_mem i q hf,← p.fromChart_mem i r hf,he]

end ProjBridge.Coordinates
end
