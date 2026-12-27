import PhaseTwo.ManuscriptEarlyFormsMatrix

/-! # Invariant nondegenerate forms from inverse symmetry of matrix coefficients -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
open Module.End
variable {M : Type} [AddCommGroup M] [Module L M] {V : H.Representation M}
   {x y v : M} {φ ψ : Module.Dual L M} {σ : L}

structure Form (V : H.Representation M) (Q : M →ₗ[L] Module.Dual L M) : Prop where
  invariant : ∀ (g : H.Point L) x y, Q (V.onPoints g x) (V.onPoints g y) = Q x y
  left : ∀ x, (∀ y, Q x y = 0) → x = 0
  right : ∀ y, (∀ x, Q x y = 0) → y = 0

theorem pair (hs : SimpleAction V.onPoints) (hn : v ≠ 0)
    (h : ∀ g, φ (V.onPoints g⁻¹ v) = σ * φ (V.onPoints g v))
    (hu : ∃ g, φ (V.onPoints g v) ≠ 0) (hσ : σ ≠ 0) :
    ∃ Q : M →ₗ[L] Module.Dual L M, Form V Q ∧ ∀ x y, Q x y = σ * Q y x := by
  obtain ⟨Q,hQ⟩ := matrix hs hn h
  have he (g : H.Point L) : Q (V.onPoints g v) = φ.comp (V.onPoints g⁻¹) := by
    apply orbit_ext hs hn
    intro k
    exact (hQ _ k).trans (represents_orbit h g k).symm
  have hsym (x y : M) : Q x y = σ * Q y x := by
    have h' : Q x = σ • Q.flip x := by
      apply orbit_ext hs hn
      intro k
      rw [hQ x k,LinearMap.smul_apply,LinearMap.flip_apply,he,LinearMap.comp_apply,smul_eq_mul]
    exact LinearMap.congr_fun h' y
  have hh (x : M) (hz : ∀ y, Q x y = 0) : x = 0 := by
    by_contra hx
    have ht : LinearMap.ker φ = ⊤ := by
      apply hs.span hx
      intro g
      have h₀ := hz (V.onPoints g⁻¹ v)
      rw [hQ,inv_inv] at h₀
      exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp h₀).resolve_left hσ)
    obtain ⟨g,hg⟩ := hu
    exact hg (by rw [LinearMap.ker_eq_top.mp ht];rfl)
  refine ⟨Q,⟨?_,hh,?_⟩,hsym⟩
  · intro g x y
    suffices (Q (V.onPoints g x)).comp (V.onPoints g) = Q x from LinearMap.congr_fun this y
    apply orbit_ext hs hn
    intro k
    rw [LinearMap.comp_apply,← mul_apply_eq_comp,← map_mul,hQ,hQ,
      ← mul_apply_eq_comp,← map_mul,mul_inv_rev,inv_mul_cancel_right]
  intro y hy
  exact hh y fun x => by rw [hsym,hy,mul_zero]

end
end PhaseTwo.Manuscript.Forms
