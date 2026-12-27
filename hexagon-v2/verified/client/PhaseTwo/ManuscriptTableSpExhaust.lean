import PhaseTwo.ManuscriptTableSpConj

/-! # §9, exhaustion of the nonidentity Weyl involutions in C₂ -/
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

theorem agree_axes {u : F.P ≃ₗ[ℤ] F.P} (ht : w B.θ = u B.θ) (hb : w B.β = u B.β) :
    w = u := LinearEquiv.ext (B.hom_ext (u := w.toLinearMap) (v := u.toLinearMap) ht hb)

variable [Infinite K] (h : d.RootSupport) (hw₀ : ∀ x, d.w₀ x = -x)
include h hw₀

/-- All nonidentity cases, allowing any involutive linear equivalence
preserving the signed roots and their metric. -/
theorem exhaustive (hw : WeylInvolution d w) (hne : w ≠ LinearEquiv.refl ℤ F.P) :
    WeylConjugate d w B.long ∨ WeylConjugate d w B.short ∨ w = d.w₀ := by
  have ht := B.axis_image hw B.θ_mem (by rw [B.θ_eq]; decide)
  rcases ht with ht|ht|ht|ht
  · rcases B.second_axis hw (.inl ht) with hb|hb
    · exact (hne (B.agree_axes ht hb)).elim
    exact .inl (B.conjugate_long h ht hb)
  · rcases B.second_axis hw (.inr ht) with hb|hb
    · have he : w = B.long := B.agree_axes (ht.trans (B.long_axes h).1.symm)
        (hb.trans (B.long_axes h).2.symm)
      exact .inl (by rw [he]; exact WeylConjugate.refl _ _)
    exact .inr (.inr (B.agree_axes (ht.trans (hw₀ _).symm) (hb.trans (hw₀ _).symm)))
  · have hb : w B.β = B.θ := by rw [← ht,hw.involutive]
    exact .inr (.inl (B.conjugate_short h ht hb))
  have hb : w B.β = -B.θ := by rw [← neg_eq_iff_eq_neg.mpr ht,map_neg,hw.involutive]
  have he : w = B.short := B.agree_axes (ht.trans (B.short_axes h).1.symm)
    (hb.trans (B.short_axes h).2.symm)
  exact .inr (.inl (by rw [he]; exact WeylConjugate.refl _ _))

omit h hw₀ [Infinite K] in
theorem θ_neg : -B.θ ≠ B.θ := by
  intro he
  have ht := congrArg B.coord he
  rw [map_neg,B.θ_eq] at ht
  exact (by decide : -((2,0) : ℤ × ℤ) ≠ (2,0)) ht

theorem nonidentity :
    B.long ≠ LinearEquiv.refl ℤ F.P ∧ B.short ≠ LinearEquiv.refl ℤ F.P ∧
    d.w₀ ≠ LinearEquiv.refl ℤ F.P := by
  refine ⟨fun e => B.θ_neg ((B.long_axes h).1.symm.trans (DFunLike.congr_fun e _)),?_,
    fun e => B.θ_neg ((hw₀ _).symm.trans (DFunLike.congr_fun e _))⟩
  intro e
  have ht : -B.β = B.θ := (B.short_axes h).1.symm.trans (DFunLike.congr_fun e _)
  exact B.axis_distinct.2 (neg_eq_iff_eq_neg.mp ht)

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
