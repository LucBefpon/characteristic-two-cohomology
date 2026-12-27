import PhaseTwo.ManuscriptTableSpExhaust

/-! # §9, pairwise distinct Weyl conjugacy classes in C₂ -/
namespace PhaseTwo.ManuscriptTable
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P} {a : F.P}

namespace Sp

namespace Based
variable (B : Based d)

variable [Infinite K] (h : d.RootSupport)
include h

theorem long_short : ¬ WeylConjugate d B.long B.short := by
  rintro ⟨v,hv,he⟩
  have hr : v B.β ∈ d.signedRoots :=
    reflections_signed_mem h.signed hv ((d.mem_signedRoots _).mpr (.inl B.β_mem))
  have ht := he B.β
  rw [(B.long_axes h).2] at ht
  have hp := (B.even_preserved v B.β).mp (by rw [B.β_eq]; decide)
  rcases B.even_root hr hp with hc|hc|hc|hc
  · rw [hc,(B.short_axes h).1] at ht
    exact B.axis_distinct.2 (neg_eq_iff_eq_neg.mp ht.symm)
  · rw [hc,map_neg,(B.short_axes h).1,neg_neg] at ht
    exact B.axis_distinct.2 ht.symm
  · rw [hc,(B.short_axes h).2] at ht
    exact B.axis_distinct.2 ht
  rw [hc,map_neg,(B.short_axes h).2,neg_neg] at ht
  exact B.axis_distinct.2 (neg_eq_iff_eq_neg.mp ht)

omit h [Infinite K] in
private theorem central (hw₀ : ∀ x, d.w₀ x = -x) (he : WeylConjugate d w d.w₀) :
    ∀ x, w x = -x := by
  obtain ⟨v,_,hv⟩ := he
  intro x
  apply v.injective
  rw [hv,hw₀,map_neg]

theorem separate (hw₀ : ∀ x, d.w₀ x = -x) :
    ¬ WeylConjugate d B.long B.short ∧ ¬ WeylConjugate d B.long d.w₀ ∧
      ¬ WeylConjugate d B.short d.w₀ := by
  refine ⟨B.long_short h,?_,?_⟩
  · intro e
    have ht := central hw₀ e B.β
    rw [(B.long_axes h).2] at ht
    have hh := congrArg B.coord ht
    rw [map_neg,B.β_eq] at hh
    exact (by decide : ((0,2) : ℤ × ℤ) ≠ -(0,2)) hh
  intro e
  have ht := central hw₀ e B.θ
  rw [(B.short_axes h).1] at ht
  exact B.axis_distinct.1 (neg_injective ht)

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
