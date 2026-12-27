import Char2AtlasOperators
import PhaseTwo.ManuscriptAtlasClosed

/-! Reduced closed subschemes. Their intrinsic vanishing ideals agree with
the usual localized ideals on affine opens, also at non-closed points. -/
namespace Char2Atlas
open TopologicalSpace PrimeSpectrum
open PhaseTwo.ManuscriptEmbedding PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
  {T : Subalgebra K E} {L : Y → Subalgebra K E} {U V : Opens Y} {Z : Set Y}

def germ (L : Y → Subalgebra K E) (x : U) : Sec L U →ₐ[K] L x.val where
  toFun s := ⟨s.val x, sec_mem s x⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem local_of_cover {ι : Type*} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (c : ∀ i, Affine L (T i))
    (cover : ∀ y : Y, ∃ i, y ∈ (c i).domain) (y : Y) : IsLocalRing (L y) := by
  obtain ⟨i, p, rfl⟩ := cover y
  obtain ⟨_, _, _, _, _, h, _⟩ := (c i).stalk p
  exact h

theorem Affine.smaller (c : Affine L T) {p : PrimeSpectrum T} (hp : c.pt p ∈ U) :
    ∃ f : T, f ∉ p.asIdeal ∧ c.basic f ≤ U := by
  obtain ⟨_, ⟨f, rfl⟩, hf, h⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show p ∈ c.pt ⁻¹' (U : Set Y) from hp) (U.isOpen.preimage c.emb.continuous)
  refine ⟨f, hf, ?_⟩
  rintro y ⟨q, hq, rfl⟩
  exact h hq

variable [∀ y, IsLocalRing (L y)]

/-- Sections mapping to zero in the residue field at every point of Z on this open. -/
def vanishing (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)]
    (Z : Set Y) (U : Opens Y) : Ideal (Sec L U) :=
  ⨅ x : U, ⨅ _ : x.val ∈ Z, (IsLocalRing.maximalIdeal (L x.val)).comap (germ L x)

theorem mem_vanishing {s : Sec L U} :
    s ∈ vanishing L Z U ↔ ∀ x : U, x.val ∈ Z → germ L x s ∈ IsLocalRing.maximalIdeal (L x.val) := by
  simp only [vanishing, Ideal.mem_iInf, Ideal.mem_comap]

theorem vanishing_restrict (i : V ≤ U) {s : Sec L U} (h : s ∈ vanishing L Z U) :
    restrict i s ∈ vanishing L Z V :=
  mem_vanishing.mpr fun x hx => mem_vanishing.mp h (Opens.inclusion i x) hx

theorem vanishing_sheaf {ι : Type*} (W : ι → Opens Y)
    (sub : ∀ i, W i ≤ U) (cover : ∀ x : U, ∃ i, x.val ∈ W i)
    (s : ∀ i, Sec L (W i)) (hs : ∀ i, s i ∈ vanishing L Z (W i))
    (agree : ∀ i j, restrict (inf_le_left : W i ⊓ W j ≤ W i) (s i) =
      restrict inf_le_right (s j)) :
    ∃! t : Sec L U, t ∈ vanishing L Z U ∧ ∀ i, restrict (sub i) t = s i := by
  obtain ⟨t, ht, hu⟩ := sheaf W sub cover s agree
  refine ⟨t, ⟨mem_vanishing.mpr ?_, ht⟩, fun v h => hu v h.2⟩
  intro x hx
  obtain ⟨i, hi⟩ := cover x
  have h := hs i
  rw [← ht i] at h
  exact mem_vanishing.mp h ⟨x.val, hi⟩ hx

namespace Affine
variable (c : Affine L T) [IsFractionRing T E]

theorem marked (p : PrimeSpectrum T) :
    Stalk p.asIdeal (L (c.pt p)) (IsLocalRing.maximalIdeal (L (c.pt p))) := by
  obtain ⟨I, h⟩ := c.stalk p
  obtain ⟨hp, ha, ht, hl, hloc, rfl⟩ := h
  exact ⟨hp, ha, ht, hl, hloc, rfl⟩

theorem zero_germ (s : Sec L U) (p : PrimeSpectrum T) (hp : c.pt p ∈ U) :
    germ L ⟨c.pt p, hp⟩ s ∈ IsLocalRing.maximalIdeal (L (c.pt p)) ↔
      Vanish p.asIdeal (s.val ⟨c.pt p, hp⟩) := by
  rw [vanish_iff (c.marked p)]
  exact ⟨fun h => ⟨sec_mem s ⟨c.pt p, hp⟩, h⟩, fun h => h.choose_spec⟩

/-- Localize the entire radical ideal J, not just a prime at its own generic point. -/
theorem localized_of_vanishing {J : Ideal T} (hr : J.IsRadical)
    (hZ : ∀ q, c.pt q ∈ Z ↔ J ≤ q.asIdeal) {s : Sec L U}
    (hs : s ∈ vanishing L Z U) (p : PrimeSpectrum T) (hp : c.pt p ∈ U) :
    LocalIdeal p.asIdeal J (s.val ⟨c.pt p, hp⟩) := by
  obtain ⟨b, a, hb, he⟩ := (c.localRing p _).mp (sec_mem s ⟨c.pt p, hp⟩)
  obtain ⟨f, hf, hsub⟩ := c.smaller hp
  have hbf := p.isPrime.mul_notMem hb hf
  refine ⟨b * (b * f), a * (b * f), p.isPrime.mul_notMem hb hbf, ?_, ?_⟩
  · simp only [Subalgebra.coe_mul, ← mul_assoc, he]
  apply hr
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro Q hQ
  by_cases h : b * f ∈ Q
  · exact Q.mul_mem_left _ h
  let q : PrimeSpectrum T := ⟨Q, hQ.2⟩
  have hq : c.pt q ∈ U := hsub (c.mem_basic.mpr fun h' => h (Q.mul_mem_left _ h'))
  have hb' : b ∉ q.asIdeal := fun h' => h (Q.mul_mem_right _ h')
  have he' : s.val ⟨c.pt q, hq⟩ * (b : E) = a := by rw [c.constant s hq hp, he]
  have hv := mem_vanishing.mp hs ⟨c.pt q, hq⟩ ((hZ q).mpr hQ.1)
  exact Q.mul_mem_right _ (((c.marked q).satisfies hb' he').choose_spec.mp hv)

theorem vanishing_iff_localized {J : Ideal T} (hr : J.IsRadical)
    (hZ : ∀ q, c.pt q ∈ Z ↔ J ≤ q.asIdeal) (h : U ≤ c.domain) (s : Sec L U) :
    s ∈ vanishing L Z U ↔ ∀ (p : PrimeSpectrum T) (hp : c.pt p ∈ U),
      LocalIdeal p.asIdeal J (s.val ⟨c.pt p, hp⟩) := by
  refine ⟨fun hs => c.localized_of_vanishing hr hZ hs, fun hs => mem_vanishing.mpr ?_⟩
  rintro ⟨y, hy⟩ hz
  obtain ⟨p, rfl⟩ := h hy
  obtain ⟨b, a, hb, he, ha⟩ := hs p hy
  exact (c.zero_germ s p hy).mpr ⟨b, a, hb, he, (hZ p).mp hz ha⟩

theorem vanishing_chart {J : Ideal T} (hr : J.IsRadical)
    (hZ : ∀ q, c.pt q ∈ Z ↔ J ≤ q.asIdeal) (a : T) :
    c.coordEquiv a ∈ vanishing L Z c.domain ↔ a ∈ J := by
  rw [c.vanishing_iff_localized hr hZ le_rfl]
  constructor
  · intro h
    obtain ⟨n, d, hd, he⟩ := clear_on_basic (J := J) (z := a) (b := 1)
      (fun p _ => h p (c.mem_domain p))
    rw [Subalgebra.coe_one, one_pow, mul_one] at he
    exact (show a = d from Subtype.ext he).symm ▸ hd
  · exact fun ha p _ => ⟨1, a, p.isPrime.one_notMem, by rw [c.coord_apply, Subalgebra.coe_one, mul_one], ha⟩

end Affine
end
end Char2Atlas
