import CharTwo.LocalTorusSaturation

/-!
# Access to a torus-fixed projective limit from a dense cell

The opposite contracted product acts with dense projective orbit
through a line fixed by the first product. On any connected closed
subgroup with such a dense orbit, a projective degeneration to the
line is already in that subgroup's orbit. We apply the common point
criterion to the actual reduced subgroup coordinate algebra.
-/
namespace CharTwo.AffineGroup
open Polynomial Symbol Projective
open scoped Pointwise
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {π : Action K (G.Point K) V} {x z : V}
    {H P Q : Subgroup (G.Point K)}

theorem OrbitLimit.vanish_le [Infinite K] (h : OrbitLimit π x z) :
    vanish K (orbit π x) ≤ vanish K (orbit π z) := by
  intro f hf
  rw [mem_vanish]
  rintro _ ⟨b,c,rfl⟩
  let p : pol K V := ⟨_,precomp f (c • π b)⟩
  obtain ⟨q,hq,he⟩ := orbit_limit_eval h p
  have hz : q = 0 := by
    apply poly_units_ext
    intro t
    obtain ⟨_,⟨g,d,rfl⟩,hv⟩ := he t
    rw [hv,eval_zero]
    apply mem_vanish.mp hf
    refine ⟨b*g,c*d,?_⟩
    rw [LinearMap.smul_apply,map_smul,map_mul,mul_apply_eq_comp,mul_smul]
  rw [hz,eval_zero] at hq
  exact hq.symm

theorem Flag.RegularCoefficients.hull (reg : Flag.RegularCoefficients π)
    (H : Subgroup (G.Point K)) :
    Flag.RegularCoefficients (π.comp (Hull.incl H).point) := by
  intro e v
  obtain ⟨a,ha⟩ := reg e v
  refine ⟨(Hull.incl H).pull a,fun g => ?_⟩
  rw [← Hom.point_eval,ha]
  rfl

theorem Flag.RegularCoefficients.line_polynomial (reg : Flag.RegularCoefficients π)
    (z : V) (c : K) (f : pol K V) :
    ∃ a : A, ∀ g : G.Point K, g.eval a = f.val (c • π g z) := by
  let y := fun u : A →ₐ[K] K => c • π ⟨u⟩ z
  have h : Family y := by
    intro e
    obtain ⟨a,ha⟩ := reg e z
    refine ⟨c • a,fun u => ?_⟩
    rw [map_smul,show u a = e (π ⟨u⟩ z) from ha _,show y _ = _ from rfl,map_smul]
  obtain ⟨a,ha⟩ := h.realize f
  exact ⟨a,fun g => ha g.eval⟩

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem cell_orbit_dense [IsDomain A] (reg : Flag.RegularCoefficients π)
    (hd : G.AllDirections ((Q : Set (G.Point K)) * (P : Set (G.Point K))))
    (n : G.Point K) (hq : ∀ q ∈ Q, n*q*n⁻¹ ∈ H)
    (hp : ∀ p ∈ P, n*p*n⁻¹ ∈ Projective.line π z) :
    vanish K (orbit (π.comp (Hull.incl H).point) z) ≤ vanish K (orbit π z) := by
  intro f hf
  rw [mem_vanish]
  rintro _ ⟨g,c,rfl⟩
  obtain ⟨a,ha⟩ := reg.line_polynomial z c f
  have hzero : (conjugate n⁻¹).pull a = 0 := by
    apply hd.dense
    rintro _ ⟨q,hq',p,hp',rfl⟩
    obtain ⟨d,he⟩ := hp p hp'
    rw [← Hom.point_eval,conjugate_at,inv_inv,ha]
    apply mem_vanish.mp hf
    refine ⟨Hull.member H (hq q hq'),c*d,?_⟩
    rw [MonoidHom.comp_apply,Hull.incl_member,mul_smul,← map_smul (π (n*q*n⁻¹)) d z,← he,
      ← mul_apply_eq_comp,← map_mul]
    simp only [mul_assoc,inv_mul_cancel_left]
  have he := congrArg (n⁻¹*g*n).eval hzero
  rw [← Hom.point_eval,conjugate_at,inv_inv,map_zero,ha] at he
  simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using he

omit [CharP K 2] in
theorem cell_orbit_access (reg : Flag.RegularCoefficients π)
    (hc : G.Connected (H : Set (G.Point K))) (hb : G.Closed (H : Set (G.Point K)))
    (hd : vanish K (orbit (π.comp (Hull.incl H).point) z) ≤ vanish K (orbit π z))
    (hor : InOrbit π z x) (hl : OrbitLimit (π.comp (Hull.incl H).point) x z) :
    ∃ g ∈ H, ∃ c : K, x = c • π g z := by
  let := Hull.domain H hc
  have he : vanish K (orbit (π.comp (Hull.incl H).point) x) =
      vanish K (orbit (π.comp (Hull.incl H).point) z) := by
    refine le_antisymm hl.vanish_le (hd.trans ?_)
    obtain ⟨b,c,rfl⟩ := hor
    intro f hf
    rw [mem_vanish]
    rintro _ ⟨y,d,rfl⟩
    exact mem_vanish.mp hf _ ⟨(Hull.incl H).point y * b,d*c,by
      rw [map_mul,mul_apply_eq_comp,mul_smul,MonoidHom.comp_apply,map_smul]⟩
  obtain ⟨g,c,hg⟩ := orbit_of_vanish (reg.hull H) he
  exact ⟨(Hull.incl H).point g,hb.test (Hull.in_subgroup H g),c,hg⟩

end
end CharTwo.AffineGroup
