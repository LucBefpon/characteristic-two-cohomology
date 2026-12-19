import CharTwo.LocalConjugation

/-!
# A uniform two-power into the central torus

A line on which the torus acts by a character generates a block
under any subgroup centralizing that torus. The odd part of the
exponent can be removed on each such block. Applying the result to
the finite translates of each regular function recovers the torus
itself via its defining equations.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice Symbol
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
    {B : Subgroup (G.Point K)} (hc : G.Connected (B : Set (G.Point K)))
    (hz : B ≤ Subgroup.centralizer (T.τ.range : Set (G.Point K)))
    {q d : ℕ} (hd : Odd d) (hp : ∀ b ∈ B, b^(q*d) ∈ T.τ.range)
    [Algebra.FiniteType K A] [CharP K 2]

include hc hz hd hp

theorem line_power {π : Action K (G.Point K) V} [Module.Finite K V]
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
  obtain ⟨c,he⟩ := hc.scalar_reduction ((reg.onSubgroup B).restrict hs) q d hd hscalar b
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
    obtain ⟨c,he'⟩ := T.line_power hc hz hd hp reg (fun t => ⟨_,hw i hi t⟩)
      (⟨x⁻¹,B.inv_mem hx⟩ : B)
    change s.restrict (x⁻¹^q) (z i) = c • z i at he'
    rw [he',map_smul,hz' i hi,smul_zero]
  rwa [hf,inv_pow,inv_inv] at he'

omit hd hp in
theorem two_power [Infinite K] (h : ∃ M : ℕ, 0 < M ∧ ∀ b ∈ B, b^M ∈ T.τ.range) :
    ∃ k : ℕ, ∀ b ∈ B, b^(2^k : ℕ) ∈ T.τ.range := by
  obtain ⟨M,hM,hm⟩ := h
  obtain ⟨k,m,hd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  exact ⟨k,T.power_into_torus hc hz hd hm⟩

end
end CharTwo.AffineGroup.Torus
