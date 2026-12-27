import PhaseTwo.ManuscriptSteinbergSelfPrimary

/-! # Removing prime-to-p factors from the centralizer exponent -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {B : Subgroup (G.Point K)} {π : Symbol.Action K B V}

variable {p : ℕ} [CharP K p] [Algebra.FiniteType K A]

theorem power_reduction [Module.Finite K V]
    (hc : G.Connected (B : Set (G.Point K))) (reg : RegularOn π) (q d : ℕ) (hd : ¬ p ∣ d)
    (hp : ∀ b : B, π b ^ (q*d) = 1) : ∀ b : B, π b ^ q = 1 := by
  let D (b : B) := ∑ i ∈ Finset.range d, (π b ^ q)^i
  obtain ⟨a,ha⟩ := reg.geo_det q d
  have hd' : (d : K) ≠ 0 := fun he => hd ((CharP.cast_eq_zero_iff K p _).mp he)
  have hn : G.ε a ≠ 0 := by
    have he : G.ε a = LinearMap.det (D 1) := ha 1
    rw [he,Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not]
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    simp only [D,map_one,one_pow,Finset.sum_const,Finset.card_range,
      ← Nat.cast_smul_eq_nsmul K,LinearMap.smul_apply,one_apply_eq_self] at hv
    exact (smul_eq_zero.mp hv).resolve_left hd'
  have hi (b : B) (h : b.val.eval a ≠ 0) : π b ^ q = 1 := by
    have hker : (D b).ker = ⊥ := by
      by_contra hm
      exact h ((ha b).trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hm))
    have hh : D b * (π b ^ q - 1) = 0 := by
      unfold D
      rw [geom_sum_mul,← pow_mul,hp,sub_self]
    apply sub_eq_zero.mp
    apply LinearMap.ext
    intro v
    exact LinearMap.ker_eq_bot'.mp hker _ (LinearMap.congr_fun hh v)
  intro b
  apply LinearMap.ext
  intro v
  by_contra! hv
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.mpr hv)
  obtain ⟨c,hc'⟩ := reg.power q v e
  have hz := hc.generic_eq a hn (c - algebraMap K A (e v)) (fun g hg => by
    rw [map_sub,hc',hi g hg,one_apply_eq_self,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]) b
  rw [map_sub,hc',AlgHom.commutes,Algebra.algebraMap_self_apply] at hz
  apply he
  rwa [map_sub,one_apply_eq_self]

theorem scalar_reduction [Module.Finite K V]
    (hc : G.Connected (B : Set (G.Point K))) (reg : RegularOn π) (q d : ℕ) (hd : ¬ p ∣ d)
    (hp : ∀ b : B, ScalarAction π (b^(q*d))) : ∀ b : B, ScalarAction π (b^q) := by
  have he (b : B) : Symbol.endConjugation π b ^ (q*d) = 1 := by
    rw [← map_pow,endConjugation_one]
    exact hp b
  intro b
  rw [← endConjugation_one,map_pow]
  exact power_reduction hc reg.endConjugation q d hd he b

variable {r : ℕ} (T : G.Torus r)
    (hc : G.Connected (B : Set (G.Point K)))
    (hz : B ≤ Subgroup.centralizer (T.τ.range : Set (G.Point K)))
    {q d : ℕ} (hd : ¬ p ∣ d) (hp : ∀ b ∈ B, b^(q*d) ∈ T.τ.range)

include hc hz hd hp

theorem line_power {π : Symbol.Action K (G.Point K) V} [Module.Finite K V]
    (reg : Flag.RegularCoefficients π) {v : V}
    (hv : ∀ t, ∃ c : K, π (T.τ t) v = c • v) (b : B) :
    ∃ c : K, π (b.val^q) v = c • v := by
  let ρ := π.comp B.subtype
  let S := Set.range fun g : B => ρ g v
  let W := Submodule.span K S
  have hs : Weights.Stable ρ W := by
    intro x
    change W ≤ W.comap (ρ x)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,rfl⟩
    exact Submodule.subset_span ⟨x*g,by dsimp only;rw [map_mul,mul_apply_eq_comp]⟩
  have hscalar (x : B) : ScalarAction hs.restrict (x^(q*d)) := by
    obtain ⟨t,ht⟩ := hp _ x.property
    obtain ⟨c,hv'⟩ := hv t
    refine ⟨c,fun w => Subtype.ext ?_⟩
    change π (x.val^(q*d)) w.val = c • w.val
    have hle : W ≤ (π (x.val^(q*d))).eigenspace c := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g,rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      change π _ (π g.val v) = c • π g.val v
      rw [← ht,← mul_apply_eq_comp,← map_mul,Subgroup.mem_centralizer_iff.mp
        (hz g.property) _ ⟨t,rfl⟩,map_mul,mul_apply_eq_comp,hv',map_smul]
    exact Module.End.mem_eigenspace_iff.mp (hle w.property)
  obtain ⟨c,he⟩ := scalar_reduction hc ((reg.onSubgroup B).restrict hs) q d hd hscalar b
  have hmem : v ∈ W := Submodule.subset_span ⟨1,by dsimp only;rw [map_one,one_apply_eq_self]⟩
  exact ⟨c,congrArg Subtype.val (he ⟨v,hmem⟩)⟩

theorem power_into_torus [Infinite K] (x : G.Point K) (hx : x ∈ B) :
    x^q ∈ T.τ.range := by
  apply T.closed.test
  intro a ha
  let W := Vertex.orbitSpan G a
  let s := orbitSpan_stable G a
  let : Module.Finite K W := Vertex.orbit_finite G a
  let reg := (Flag.regular_coefficients G).restrict s
  let f : W →ₗ[K] K := G.ε.toLinearMap.comp W.subtype
  let v : W := ⟨a,Vertex.orbit_mem G a⟩
  have hf (g : G.Point K) : f (s.restrict g v) = g⁻¹.eval a := by
    change G.ε (G.regularL g a) = _
    rw [← G.regular_one,G.regular_left,mul_one,G.regular_apply]
  obtain ⟨S,z,he,hw,hv⟩ := T.weight_expansion (Module.finBasis K W) reg v
  have hz' (i : Lattice r) (hi : i ∈ S) : f (z i) = 0 := by
    apply coefficient_zero (K := K) S (fun j => f (z j)) _ i hi
    intro t
    have hh := congrArg f (he t)
    simp only [map_sum,map_smul,hf] at hh
    rw [hh]
    exact ha _ (T.τ.range.inv_mem ⟨t,rfl⟩)
  have he' : f (s.restrict (x⁻¹^q) v) = 0 := by
    rw [← hv,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨c,he'⟩ := line_power T hc hz hd hp reg (fun t => ⟨_,hw i hi t⟩)
      (⟨x⁻¹,B.inv_mem hx⟩ : B)
    change s.restrict (x⁻¹^q) (z i) = c • z i at he'
    rw [he',map_smul,hz' i hi,smul_zero]
  rwa [hf,inv_pow,inv_inv] at he'

omit hd hp in
theorem p_power [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (h : ∃ M : ℕ, 0 < M ∧ ∀ b ∈ B, b^M ∈ T.τ.range) :
    ∃ k : ℕ, ∀ b ∈ B, b^(p^k : ℕ) ∈ T.τ.range := by
  obtain ⟨M,hM,hm⟩ := h
  obtain ⟨k,m,hd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' p (Fact.out : p.Prime).ne_one
  exact ⟨k,power_into_torus T hc hz hd hm⟩

end Centralizer

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
