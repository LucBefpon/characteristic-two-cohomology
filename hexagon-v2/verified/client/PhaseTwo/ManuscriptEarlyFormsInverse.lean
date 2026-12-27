import PhaseTwo.ManuscriptEarlyFormsCoefficient
import PhaseTwo.ManuscriptEarlyFormsPair

/-! # Inverse symmetry of the extremal coefficient and the invariant form -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {m n : ℤ}

namespace Match
variable (e : Match d E) (P : Pins E)
open Module.End
variable [Infinite L] {M : Type} [AddCommGroup M] [Module L M] {V : H.Representation M}
   {x y v : M} {φ ψ : Module.Dual L M} {σ : L}
variable [Infinite K] [Algebra.FiniteType L B] [IsDomain B]

theorem inverse (hs : d.RootSupport) (hex : d.Expansion)
    (w : d.InvolutiveLongest) (geom : Geometry E)
    (ha : a ∈ d.Γ) (hx : Highest E V (e.wt a) v)
    (hφ : ∀ u ∈ upper E, φ (V.onPoints u (V.onPoints (e.longest P) v)) = 1) :
    ∀ g, φ (V.onPoints g⁻¹ v) = sign L (d.degree a) * φ (V.onPoints g v) := by
  let s := sign L (d.degree a)
  obtain ⟨z,hz⟩ := rational_coefficients V φ v
  have hz' : H.σ z - s • z = 0 := by
    apply e.cell P geom (hs.opposes hex) w hex
    intro u hu t y hy
    rw [map_sub,map_smul,← Point.inv_eval,hz,hz,smul_eq_mul,sub_eq_zero]
    exact e.at_cell P hex ha hx hs geom.support hφ hu t hy
  intro g
  have h := congrArg g.eval hz'
  rw [map_sub,map_smul,← Point.inv_eval,hz,hz,smul_eq_mul,map_zero,sub_eq_zero] at h
  exact h

include P in
theorem signed (hs : d.RootSupport) (hex : d.Expansion)
    (w : d.InvolutiveLongest) (geom : Geometry E)
    (ha : a ∈ d.Γ) (hx : Highest E V (e.wt a) v) (hir : SimpleAction V.onPoints) :
    ∃ Q : M →ₗ[L] Module.Dual L M, Form V Q ∧ ∀ x y, Q x y = sign L (d.degree a) * Q y x := by
  obtain ⟨φ,hφ⟩ := e.coefficient P hex ha hx geom.support
  apply Forms.pair hir hx.nonzero (e.inverse P hs hex w geom ha hx hφ) _ (sign_ne _ _)
  refine ⟨e.longest P,?_⟩
  have h := hφ 1 (upper E).one_mem
  rw [map_one,one_apply_eq_self] at h
  exact h.trans_ne one_ne_zero

end Match

end
end PhaseTwo.Manuscript.Forms
