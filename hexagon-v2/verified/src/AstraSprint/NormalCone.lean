import AstraSprint.Saturation
import ExtensionA204.FaceAndDoubleRees

/-!
# The scheme tangent cone at 1 is reduced over the entire normal locus of N

Public v1, Corollary labelled cor:normalcone. Here Z is the full involution variety.
The proof uses the actual Rees inclusion, the generic rank comparison, and
the map to the restricted nullcone constructed in the preceding development.
-/
namespace CharTwo.AstraSprint
noncomputable section
open CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees
set_option autoImplicit false
set_option maxHeartbeats 1200000

section Local
variable {T B : Type} [CommRing T] [CommRing B] [IsDomain B]

/-- Criterion for reducedness at a point via the annihilators of functions
vanishing on a domain quotient. -/
theorem reduced_at_of_kill (f : T →+* B) (p : Ideal B) [p.IsPrime]
    (kill : ∀ x, f x = 0 → ∃ u, f u ∉ p ∧ u*x = 0) :
    IsReduced (Localization.AtPrime (p.comap f)) := by
  let q := p.comap f
  let L := Localization.AtPrime q
  constructor
  intro z hz
  obtain ⟨⟨x,s⟩,hs⟩ := IsLocalization.surj q.primeCompl z
  change z * algebraMap T L s.val = algebraMap T L x at hs
  have hnil : IsNilpotent (algebraMap T L x)  := by
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, by rw [← hs, mul_pow, hn, zero_mul]⟩
  obtain ⟨n, hn⟩ := hnil
  rw [← map_pow, ← map_zero (algebraMap T L)] at hn
  obtain ⟨a, ha⟩ := (IsLocalization.eq_iff_exists q.primeCompl L).mp hn
  rw [mul_zero] at ha
  have han : f a.val ≠ 0 := fun he => a.property (show f a.val ∈ p from he.symm ▸ p.zero_mem)
  have hfx : f x = 0 := by
    have h := congrArg f ha
    rw [map_mul, map_pow, map_zero] at h
    exact IsReduced.eq_zero _ ⟨n, (mul_eq_zero.mp h).resolve_left han⟩
  obtain ⟨u, hu, hux⟩ := kill x hfx
  have h0 : algebraMap T L x = 0 := by
    rw [← map_zero (algebraMap T L), IsLocalization.eq_iff_exists q.primeCompl L]
    exact ⟨⟨u, hu⟩, by simpa using hux⟩
  exact (IsLocalization.map_units L s).mul_right_cancel (by rw [hs, h0, zero_mul])

end Local

section Full
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Family CharTwo.Symbol

/-- Every element of the actual tangent ring vanishing on N is killed by
a denominator in any multiplicative system giving a normal localization. -/
theorem kill_on_normal_open (red : G.Reductive)
    (M : Submonoid G.Cone) (hle : M ≤ nonZeroDivisors G.Cone)
    (hn : IsIntegrallyClosed (Localization M))
    (z : Gr (adic (Highest.involutionMaximal G))) (hz : grAdicToCone red z = 0) :
    ∃ u, grAdicToCone red u ∈ M ∧ u*z = 0 := by
  classical
  let n := Highest.involutionMaximal G
  let H := (G.involutionAction red.smooth).firstInvariants
  obtain ⟨⟨F⟩, hF⟩ := root_data_existence K G red
  obtain ⟨d⟩ := hF F
  obtain ⟨r⟩ := (d.degrees red).existence
  obtain ⟨_, _, o, _⟩ := (d.degrees red).both r (r.negative red)
  let _ : IsDomain G.Involutions := o.group.domain
  let _ : IsDomain G.Cone := o.lie.domain
  let _ : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let _ : IsDomain (Gr (subFilt n H)) := grSubFilt_isDomain red
  let _ : IsDomain (reesS K n) := reesS_isDomain n
  let _ : IsDomain (reesA K n H) := reesA_isDomain n H
  let _ : Algebra.FiniteType K (reesS K n) := finite_adic K n
  let _ : IsReduced (tangentConeGeneric K n H) :=
    (cor_normalcone_involution_generically_reduced red).2.2
  let j := (reesIncl n H).toRingHom
  let sp := (special K (adic n)).toRingHom
  let f := (grAdicToCone red).toRingHom.comp sp
  have hf : Function.Surjective f := (grAdicToCone_surjective red).comp (special_surjective K (adic n))
  let π := t K (subFilt n H)
  have hπ : Prime π := (Ideal.span_singleton_prime (t_A_ne_zero n H)).mp (span_t_isPrime n H)
  have hπsp : sp (j π) = 0 := (special_zero K (adic n) _).mpr (by
    change t K (adic n) ∣ reesIncl n H (t K (subFilt n H))
    rw [reesIncl_t])
  have hπf : f (j π) = 0 := by
    unfold f; rw [RingHom.comp_apply, hπsp, map_zero]
  have hsq : ∀ s : G.Involutions, s^2 ∈ H :=
    fun s => AlgebraAction.squares_le (G.involutionAction red.smooth) (sq_mem K s)
  have gen : ∀ x, f x = 0 → ∃ s, f s ≠ 0 ∧ j π ∣ s*x := by
    intro x hx
    have hnil : IsNilpotent (sp x) := by
      rw [← mem_nilradical, ← ker_grAdicToCone red, RingHom.mem_ker]
      exact hx
    let D := (nonZeroDivisors (Gr (subFilt n H))).map (grIncl n H).toMonoidHom
    let L := tangentConeGeneric K n H
    have hg : algebraMap (Gr (adic n)) L (sp x) = 0 :=
      IsReduced.eq_zero _ (hnil.map _)
    rw [← map_zero (algebraMap (Gr (adic n)) L)] at hg
    obtain ⟨⟨_, a, ha, rfl⟩, he⟩ := (IsLocalization.eq_iff_exists D L).mp hg
    obtain ⟨s, hs⟩ := special_surjective K (adic n) (grIncl n H a)
    change sp s = grIncl n H a at hs
    refine ⟨s, ?_, ?_⟩
    · change grAdicToCone red (sp s) ≠ 0
      rw [hs, grAdicToCone_comp_grIncl red]
      exact (map_ne_zero_iff _ (evalExt_injective red)).mpr
        ((map_ne_zero_iff _ (grSubFiltEquivExt red).injective).mpr (nonZeroDivisors.ne_zero ha))
    · change reesIncl n H (t K (subFilt n H)) ∣ _
      rw [reesIncl_t, ← special_zero K (adic n)]
      change sp (s*x) = 0
      rw [map_mul, hs]
      exact he.trans (mul_zero _)
  obtain ⟨x, hzx⟩ := special_surjective K (adic n) z
  change sp x = z at hzx
  obtain ⟨u, hu, hux⟩ := cancel_at_normal (K := K) j (reesIncl_injective n H)
    (reesS_sq_mem_range n H hsq) π hπ f hπf hf gen M hle hn x (by
      change grAdicToCone red (sp x) = 0
      rwa [hzx])
  refine ⟨sp u, hu, ?_⟩
  rw [← hzx, ← map_mul]
  obtain ⟨v, hv⟩ := hux
  rw [hv, map_mul, hπsp, zero_mul]

/-- Public v1 cor:normalcone, first sentence for Z = I. For *every* normal
prime of the restricted nullcone the corresponding local ring of the
scheme tangent cone of the involution variety at 1 is reduced. -/
theorem reduced_over_normal_locus (red : G.Reductive)
    (p : Ideal G.Cone) [p.IsPrime] (hn : IsIntegrallyClosed (Localization.AtPrime p)) :
    IsReduced (Localization.AtPrime (p.comap (grAdicToCone red).toRingHom)) := by
  obtain ⟨⟨F⟩, hF⟩ := root_data_existence K G red
  obtain ⟨d⟩ := hF F
  obtain ⟨r⟩ := (d.degrees red).existence
  obtain ⟨_, _, o, _⟩ := (d.degrees red).both r (r.negative red)
  let _ : IsDomain G.Cone := o.lie.domain
  have hle : p.primeCompl ≤ nonZeroDivisors G.Cone :=
    fun _ h => mem_nonZeroDivisors_of_ne_zero fun h0 => h (h0.symm ▸ p.zero_mem)
  exact reduced_at_of_kill (grAdicToCone red).toRingHom p
    (kill_on_normal_open red p.primeCompl hle hn)

/-- If N is normal, the canonical map from the scheme tangent ring to k[N]
is injective. This uses the multiplicative set {1}. -/
theorem grAdicToCone_injective (red : G.Reductive) (hn : IsIntegrallyClosed G.Cone) :
    Function.Injective (grAdicToCone red) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let M : Submonoid G.Cone := ⊥
  have hloc : IsIntegrallyClosed (Localization M) :=
    IsIntegrallyClosed.of_equiv (IsLocalization.atUnits G.Cone M (S := Localization M) bot_le).toRingEquiv
  obtain ⟨u, hu, hux⟩ := kill_on_normal_open red M bot_le hloc x hx
  have he : grAdicToCone red u = 1 := hu
  have hnil : IsNilpotent (u-1) := by
    rw [← mem_nilradical, ← ker_grAdicToCone red, RingHom.mem_ker]
    change grAdicToCone red (u-1) = 0
    rw [map_sub, he, map_one, sub_self]
  have hunit : IsUnit u := by
    simpa using hnil.isUnit_one_add
  exact hunit.mul_left_cancel (hux.trans (mul_zero _).symm)

/-- The scheme tangent cone equals N when N is normal. -/
def tangentEquivOfNormal (red : G.Reductive) (hn : IsIntegrallyClosed G.Cone) :
    Gr (adic (Highest.involutionMaximal G)) ≃ₐ[K] G.Cone :=
  AlgEquiv.ofBijective (grAdicToCone red)
    ⟨grAdicToCone_injective red hn, grAdicToCone_surjective red⟩

theorem initial_eq_radical_of_normal (red : G.Reductive) (hn : IsIntegrallyClosed G.Cone) :
    Highest.involutionInitialIdeal G red.smooth = G.polyD.equations.radical := by
  ext p
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h := (Highest.tangentConeEquiv G red.smooth).injective
  rw [← (map_eq_zero_iff _ h), ← (map_eq_zero_iff _ (grAdicToCone_injective red hn))]
  change grAdicToCone red (Highest.tangentConeMap G p) = 0 ↔ _
  rw [grAdicToCone_tangentConeMap]
  exact Ideal.Quotient.eq_zero_iff_mem

end Full
end
end CharTwo.AstraSprint
