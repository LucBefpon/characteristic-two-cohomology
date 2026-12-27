import CharTwo.CartanFraction
import CharTwo.DominantGenerators

/-! # A single translated cell works for every section at a given valuation -/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [Field L] [Algebra K L]

theorem Arc.leftPull_injective (g : G.Point K) : Function.Injective (leftPull g) := by
  have h : Function.LeftInverse (leftPull g⁻¹) (leftPull g) := by
    intro x
    rw [← AlgHom.comp_apply,← leftPull_mul,inv_mul_cancel,leftPull_one,AlgHom.id_apply]
  exact h.injective

variable (j : A →ₐ[K] L) (hj : Function.Injective j)
  (V : Subalgebra K L) (hv : ∀ z : L, z ∈ V ∨ z⁻¹ ∈ V)

include hj hv in
theorem translate_maximum {x : A} (hx : x ≠ 0) (G : AffineGroup K A) :
    ∃ g : G.Point K, ∀ k : G.Point K, j (Arc.leftPull k x) / j (Arc.leftPull g x) ∈ V := by
  let W := Vertex.orbitSpan G x
  let := Vertex.orbit_finite G x
  let f := j.toLinearMap.domRestrict W
  let y (g : G.Point K) : W := ⟨Arc.leftPull g x,Submodule.subset_span ⟨g,rfl⟩⟩
  refine Valuative.maximum V hv f y (fun g => ?_)
  exact (map_ne_zero_iff j hj).mpr ((map_ne_zero_iff _ (Arc.leftPull_injective g)).mpr hx)

namespace Flag.Data.OrdinaryData
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  {F : G.Flag} {d : F.Data} (p : d.OrdinaryData)
  (ha : ∀ i ∈ d.atoms, ∀ x ∈ d.inducedSpace i.val, j x ∈ V)

include ha in
omit [CharP K 2] [Algebra.FiniteType K A] in
theorem bounded_denominator (g : G.Point K) (i : d.Λ) :
    j (Arc.leftPull g (p.topSection i)) ∈ V := by
  refine p.expansion.induction (P := fun i => j (Arc.leftPull g (p.topSection i)) ∈ V)
    ?_ ?_ ?_ i
  · rw [p.topSection_zero,map_one,map_one]
    exact V.one_mem
  · intro b hb
    exact ha b hb _ (d.inducedSpace_stable _ g _ (p.topSection_mem b))
  intro b c hb hc
  rw [← p.topSection_mul,map_mul,map_mul]
  exact V.mul_mem hb hc

variable [IsDomain A] (h : p.parameters.RootSpaces) (hc : F.T.SelfCentralizing) (hr : d.NoDouble)

include hj hv ha h hc hr in
theorem bounded {i : d.Λ} {x : A} (hx : x ∈ d.inducedSpace i.val) : j x ∈ V := by
  let w := regularWeight h.support.signed p.opposes
  obtain ⟨g,hg⟩ := translate_maximum j hj V hv (p.topSection_ne w) G
  let k := j.comp (Arc.leftPull g)
  have hk : Function.Injective k := hj.comp (Arc.leftPull_injective g)
  have hb (b : d.roots) : k (p.sectionData.testSection w b) / k (p.topSection w) ∈ V := by
    have he := hg (g*(p.parameters.root _ b.property).n)
    rw [Arc.leftPull_mul,AlgHom.comp_apply] at he
    exact he
  have hy : Arc.leftPull g⁻¹ x ∈ d.inducedSpace i.val := d.inducedSpace_stable _ _ _ hx
  have ht := p.sectionData.bound_ratios k hk h hc hr V hv hb (i := i) hy
  have hd : k (p.sectionData.topSection i) ∈ V := p.bounded_denominator j V ha g i
  have hm := V.mul_mem ht hd
  rw [div_mul_cancel₀ _ (p.sectionData.denominator k hk _)] at hm
  change j (Arc.leftPull g (Arc.leftPull g⁻¹ x)) ∈ V at hm
  rwa [← AlgHom.comp_apply (Arc.leftPull g),← Arc.leftPull_mul,mul_inv_cancel,Arc.leftPull_one,AlgHom.id_apply] at hm

end Flag.Data.OrdinaryData
end
end CharTwo.AffineGroup
