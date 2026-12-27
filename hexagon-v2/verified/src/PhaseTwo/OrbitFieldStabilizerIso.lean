import PhaseTwo.OrbitFieldStabilizerNumber

/-! # Transport of common infinitesimal stabilizers by isomorphisms -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
open CharTwo.AstraSprint.Levi
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
variable {B : Type} [CommRing B] [Algebra K B] {H : AffineGroup K B}
    (e : G.Isomorphism H)

theorem iso_tangent : Function.Bijective e.hom.tangent := by
  have h₁ : Function.LeftInverse e.inv.tangent e.hom.tangent := by
    intro v
    apply Subtype.ext
    apply Dual.ext
    intro a
    rw [Hom.tangent_apply,Hom.tangent_apply]
    exact congrArg v.val.lin (e.coordinates.apply_symm_apply a)
  have h₂ : Function.RightInverse e.inv.tangent e.hom.tangent := by
    intro v
    apply Subtype.ext
    apply Dual.ext
    intro a
    rw [Hom.tangent_apply,Hom.tangent_apply]
    exact congrArg v.val.lin (e.coordinates.symm_apply_apply a)
  exact ⟨h₁.injective,h₂.surjective⟩

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {p : Null G} {q : Invol G} {x : Null H} {y : Invol H}

theorem iso_common (hx : e.hom.tangent p.val = x.val) (hy : e.hom.point q.val = y.val) :
    (commonKernel p q).map e.hom.tangent = commonKernel x y := by
  have h (v : G.lie) : v ∈ commonKernel p q ↔ e.hom.tangent v ∈ commonKernel x y := by
    rw [commonKernel,commonKernel,Submodule.mem_inf,Submodule.mem_inf,
      Rep.mem_diff_kernel,Rep.mem_diff_kernel,LinearMap.mem_ker,LinearMap.mem_ker,← hx,← hy,
      ← Rep.tangent_bracket,← Hom.adjoint_map,(iso_tangent e).injective.eq_iff,
      map_eq_zero_iff _ (iso_tangent e).injective]
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (h _).mp hw
  intro hv
  obtain ⟨w,rfl⟩ := (iso_tangent e).surjective v
  exact ⟨w,(h w).mpr hv,rfl⟩

theorem iso_dimension (hx : e.hom.tangent p.val = x.val) (hy : e.hom.point q.val = y.val) :
    finrank K (commonKernel x y) = finrank K (commonKernel p q) := by
  rw [← iso_common e hx hy]
  exact LinearEquiv.finrank_map_eq (LinearEquiv.ofBijective _ (iso_tangent e)) _

variable [IsAlgClosed K]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem iso_levi (red : G.Reductive) : IsLevi e.hom := by
  apply isLevi_of_centralizer red e.coordinates.surjective (Torus.trivial H)
  apply Subgroup.ext
  intro u
  constructor
  · intro _
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨t,rfl⟩
    change 1 * u = u * 1
    rw [one_mul,mul_one]
  intro _
  exact (e.points K).surjective u

theorem iso_pair (red : G.Reductive) (redH : H.Reductive)
    (hx : e.hom.tangent p.val = x.val) (hy : e.hom.point q.val = y.val) :
    Pair red p q ↔ Pair redH x y := by
  have h : (expPoint redH x).val = e.hom.point (expPoint red p).val := by
    have ht := expPoint_levi red redH e.hom (iso_levi e red) p
    exact (congrArg (fun z => (expPoint redH z).val) (Subtype.ext hx.symm)).trans ht
  rw [pair_closed,pair_closed,Subtype.ext_iff,Subtype.ext_iff,h,← hy]
  exact (e.points K).injective.eq_iff.symm

end
end PhaseTwo.OrbitFieldStabilizer
