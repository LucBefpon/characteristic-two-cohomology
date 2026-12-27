import PhaseTwo.RootLineNormalized

/-! # Recovering the parameter of any rational point on a root subgroup -/
namespace PhaseTwo.RootLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.AstraSprint Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]

theorem closed_parameter {R : Type} [CommRing R] [Algebra K R]
    (φ : (additiveLine K).Hom G) (hφ : φ.ClosedImmersion) (u : R) :
    (∃ g : G.Point K, φ.point (linePoint K u) = base R g) ↔ u ∈ (algebraMap K R).range := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨x,hx⟩ := hφ X
    refine ⟨g.eval x,?_⟩
    have he := congrArg (fun y : G.Point R => y.eval x) hg
    change aeval u (φ.pull x) = algebraMap K R (g.eval x) at he
    rwa [hx,aeval_X,eq_comm] at he
  rintro ⟨t,rfl⟩
  refine ⟨φ.point (linePoint K t),?_⟩
  change _ = Point.extend (Algebra.ofId K R) _
  rw [map_linePoint]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A]

theorem vector_parameter (v : G.lie) (hv : v ≠ 0) (u : L) :
    (∃ w : G.lie, u • KernelField.vector L v = KernelField.vector L w) ↔
      u ∈ (algebraMap K L).range := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨x,hx⟩ : ∃ x : A, v.val.lin x ≠ 0 := by
      by_contra! hh
      exact hv (Subtype.ext (Dual.ext fun x => hh x))
    have e := congrArg (fun y : (G.extendField L).lie => y.val.lin ((1 : L) ⊗ₜ[K] x)) hw
    change u * (KernelField.vector L v).val.lin ((1 : L) ⊗ₜ[K] x) =
      (KernelField.vector L w).val.lin ((1 : L) ⊗ₜ[K] x) at e
    rw [KernelField.vector_eval,KernelField.vector_eval] at e
    refine ⟨w.val.lin x / v.val.lin x,?_⟩
    rw [map_div₀,← e,mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hx)]
  rintro ⟨t,rfl⟩
  refine ⟨t • v,?_⟩
  apply KernelField.vector_ext L
  intro x
  change algebraMap K L t * (KernelField.vector L v).val.lin ((1 : L) ⊗ₜ[K] x) =
    (KernelField.vector L (t • v)).val.lin ((1 : L) ⊗ₜ[K] x)
  rw [KernelField.vector_eval,KernelField.vector_eval,← map_mul]
  rfl

end
end PhaseTwo.RootLine

