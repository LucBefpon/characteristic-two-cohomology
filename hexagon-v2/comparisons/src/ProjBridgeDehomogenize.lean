import ProjBridgePrimes

/-! An arbitrary relevant homogeneous prime lies in a standard chart.
The proof uses its own residue field to normalize a surviving coordinate. -/
noncomputable section
namespace ProjBridge.Coordinates
open MvPolynomial PrimeSpectrum
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {T : ι → Subalgebra K E}
    (p : Coordinates T) (q : p.Model) (i : ι) (hi : X i ∉ q.val.val.asIdeal)

abbrev residueDomain := MvPolynomial ι K ⧸ q.val.val.asIdeal

abbrev residueField := FractionRing (p.residueDomain q)

def residue : MvPolynomial ι K →ₐ[K] p.residueField q :=
  (IsScalarTower.toAlgHom K (p.residueDomain q) (p.residueField q)).comp
    (Ideal.Quotient.mkₐ K q.val.val.asIdeal)

theorem residue_zero (f : MvPolynomial ι K) :
    p.residue q f = 0 ↔ f ∈ q.val.val.asIdeal := by
  change algebraMap (p.residueDomain q) (p.residueField q)
    (Ideal.Quotient.mk q.val.val.asIdeal f) = 0 ↔ _
  rw [IsFractionRing.to_map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]

def normalize : MvPolynomial ι K →ₐ[K] p.residueField q :=
  aeval ((p.residue q (X i))⁻¹ • ((p.residue q) ∘ X))

include hi in
theorem normalize_one : p.normalize q i (X i) = 1 := by
  rw [normalize,aeval_X,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  exact inv_mul_cancel₀ (mt (p.residue_zero q (X i)).mp hi)

include hi in
theorem normalize_zero {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    p.normalize q i f = 0 ↔ f ∈ q.val.val.asIdeal := by
  have hn := mt (p.residue_zero q (X i)).mp hi
  rw [normalize,eval_scale hf,← aeval_unique (p.residue q),mul_eq_zero,
    or_iff_right (pow_ne_zero n (inv_ne_zero hn)),p.residue_zero]

include hi in
theorem factor_chart :
    RingHom.ker (p.chartMap i).toRingHom ≤ RingHom.ker (p.normalize q i).toRingHom := by
  change RingHom.ker (p.chartMap i) ≤ _
  rw [p.chart_kernel]
  apply Ideal.span_le.mpr
  rintro f (rfl | ⟨⟨n,hf⟩,he⟩)
  · change p.normalize q i (X i - 1) = 0
    rw [map_sub,p.normalize_one q i hi,map_one,sub_self]
  · have hq : p.homogeneousIdeal ≤ q.val.val.asIdeal := q.property
    exact (p.normalize_zero q i hi hf).mpr (hq ((p.equation_iff hf).mpr he))

def localPoint : PrimeSpectrum (T i) :=
  let u := (p.chartMap i).liftOfSurjective (p.chart_surj i) (p.normalize q i) (p.factor_chart q i hi)
  ⟨RingHom.ker u,RingHom.ker_isPrime _⟩

theorem from_localPoint : p.fromChart i (p.localPoint q i hi) = q := by
  apply p.point_ext
  intro n f hf
  rw [p.fromChart_mem _ _ hf]
  change (p.chartMap i).liftOfSurjective (p.chart_surj i) (p.normalize q i) (p.factor_chart q i hi)
    (p.chartMap i f) = 0 ↔ _
  rw [AlgHom.liftOfSurjective_apply,p.normalize_zero q i hi hf]

theorem chart_range : Set.range (p.fromChart i) = {u | X i ∉ u.val.val.asIdeal} := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨s,rfl⟩
    change X i ∉ (p.fromChart i s).val.val.asIdeal
    rw [p.fromChart_mem i s (isHomogeneous_X K i),p.chart_omitted]
    exact s.isPrime.one_notMem
  · intro hr
    exact ⟨p.localPoint r i hr,p.from_localPoint r i hr⟩

end ProjBridge.Coordinates
end
