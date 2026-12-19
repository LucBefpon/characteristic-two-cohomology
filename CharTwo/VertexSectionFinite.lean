import CharTwo.VertexSaturation
import CharTwo.SymbolSectionExtension

/-!
# Finiteness of sections on a union of principal opens

A finite map to a domain with nilpotent kernel embeds reduced sections
in the fraction field of the domain. Linear Noether normalization in that
domain supplies a uniform denominator once two polynomial parameters
vanish on the excluded set. This applies before cohomology itself is
known to be reduced.
-/

noncomputable section
namespace CharTwo.Vertex.Normalize

open Cover Symbol.SectionPull
set_option autoImplicit false

variable {ι σ K R A : Type} [Field K] [CommRing R] [CommRing A]
  [Algebra K R] [Algebra K A] [IsDomain A] {L : Submodule K A} {w : σ → A}

theorem Normalized.open_nonempty [Nonempty σ] (h : Normalized L w)
    (r : ι → A) (hp : ∀ i, w i ∈ (Ideal.span (Set.range r)).radical) :
    ∃ i, r i ≠ 0 := by
  by_contra hzero
  have hbot : Ideal.span (Set.range r) ≤ ⊥ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (by_contra fun hi => hzero ⟨i,hi⟩ : r i = 0)
  obtain ⟨j⟩ := (inferInstance : Nonempty σ)
  obtain ⟨n,hn⟩ := hp j
  exact pow_ne_zero n (h.coord_ne j) (hbot hn)

theorem field_cover (r : ι → R) (f : R →ₐ[K] A) (hn : ∃ i, f (r i) ≠ 0) :
    Ideal.span (Set.range (((IsScalarTower.toAlgHom K A (FractionRing A)).comp f) ∘ r)) = ⊤ := by
  obtain ⟨i,hi⟩ := hn
  refine Ideal.eq_top_of_isUnit_mem _ (x := algebraMap A (FractionRing A) (f (r i)))
    (Ideal.subset_span ⟨i,rfl⟩) ?_
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hi)

variable [Fintype ι] [DecidableEq ι]

/-- A simultaneous finiteness and domain assertion. The excluded locus
need only contain no point where some normalization parameter is a unit. -/
theorem finite_sections [Nontrivial σ] [IsNoetherianRing R] (r : ι → R) [IsReduced ↥(sections r)]
    (f : R →ₐ[K] A) (hf : f.toRingHom.Finite) (hk : ∀ a, f a = 0 → IsNilpotent a)
    (h : Normalized L w) (hp : ∀ i, w i ∈ (Ideal.span (Set.range (f ∘ r))).radical) :
    Module.Finite R ↥(sections r) ∧ IsDomain ↥(sections r) := by
  let F := FractionRing A
  let e := algebraMap A F
  have he : Function.Injective e := IsFractionRing.injective A F
  let a := (IsScalarTower.toAlgHom K A F).comp f
  have cover : Ideal.span (Set.range (a ∘ r)) = ⊤ :=
    field_cover r f (h.open_nonempty _ hp)
  let g := pull r a cover
  have hg : Function.Injective g := by
    apply pull_injective
    intro b hb
    have hz := hk b ((map_eq_zero_iff e he).mp hb)
    exact (hz.map (res r)).eq_zero
  obtain ⟨c,hc,hu⟩ := h.uniform_of_cover he _ hp
  refine ⟨finite_of_uniform f.toRingHom hf g.toRingHom hg he (pull_res r a cover) hc ?_,
    Function.Injective.isDomain g hg⟩
  intro x
  apply hu
  intro i
  obtain ⟨n,b,hb⟩ := clear r x i
  refine ⟨n,f b,?_⟩
  change e (f (r i) ^ n) * g x = e (f b)
  rw [mul_comm,← map_pow]
  exact value_mul r a cover x hb

end CharTwo.Vertex.Normalize
