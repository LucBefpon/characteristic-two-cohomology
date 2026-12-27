import PhaseTwo.SpanEven

/-! # The even translate law forces a Lie eigenline -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC


variable {f : A}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem differential_transfer (sep : G.separating) (f : A) (ℓ : A →ₗ[K] K)
    (h : ∀ g : G.Point K, ℓ (G.regularR g f) = 0) (v : G.lie) : ℓ (field G v f) = 0 := by
  have he : G.rightRegular.rep.coeff ℓ f = 0 := by
    apply sep
    intro g
    change (G.pointDual g).lin _ = _
    rw [Representation.coeff_eval,point_action,h,map_zero]
  rw [← show v.val.lin (G.rightRegular.rep.coeff ℓ f) = ℓ (field G v f)
    from G.rightRegular.rep.coeff_eval ℓ v.val f,he,map_zero]

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem field_square (v : G.lie) (x : A) : field G v (x^2) = 0 := by
  rw [pow_two,field_product,twice K]

theorem RightSquares.zero (h : RightSquares G f) (red : G.Reductive)
    {v : G.lie} (hv : G.rsq v = 0) : field G v f = 0 := by
  let := red.domain
  have sep := G.separating_of_smooth red.smooth
  let ℓ : A →ₗ[K] A := (field G v).comp ((LinearMap.mul K A) f)
  have he (g : G.Point K) : ℓ (G.regularR g f) = 0 := by
    obtain ⟨a,ha⟩ := h g
    change field G v (f * G.regularR g f) = _
    rw [mul_comm,ha,field_square]
  have hzero : ℓ (field G v f) = 0 := by
    apply sep
    intro g
    rw [map_zero]
    exact differential_transfer sep f (g.eval.toLinearMap.comp ℓ)
      (fun u => by rw [LinearMap.comp_apply,he,map_zero]) v
  have hsq : field G v (field G v f) = 0 := by
    have h' : v.val * v.val = 0 := congrArg Subtype.val hv
    change G.rightRegular.rep.action v.val (G.rightRegular.rep.action v.val f) = _
    rw [← mul_apply_eq_comp,← map_mul,h',map_zero]
    rfl
  change field G v (f * field G v f) = 0 at hzero
  rw [field_product,hsq,mul_zero,zero_add] at hzero
  exact (mul_self_eq_zero.mp hzero)

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem eig_product (sep : G.separating) (g : G.Point K) (v : G.lie)
    (c : K) (he : field G v f = c • f) :
    field G v (G.regularL g f * f) = 0 := by
  rw [field_product,Cartier.commute sep,he,map_smul,mul_smul_comm,mul_smul_comm,
    mul_comm f,twice K]

theorem RightSquares.left (h : RightSquares G f) (red : G.Reductive)
    (d : F.Data) (hf : F.Minor lam f) : LeftSquares G f := by
  let := red.domain
  have sep := G.separating_of_smooth red.smooth
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  intro g
  suffices (G.regularL g f * f) ∈ squares K A by
    obtain ⟨z,hz⟩ := (mem_squares_iff (K := K) _).mp this
    exact ⟨z,hz.symm⟩
  apply smooth_square sep red.smooth
  intro v
  let ℓ : G.lie →ₗ[K] A := (LinearMap.applyₗ (R := K) (M₂ := A) (G.regularL g f*f)).comp (field G)
  change v ∈ LinearMap.ker ℓ
  apply d.weightProj_induction
  intro a
  rw [LinearMap.mem_ker]
  change field G (d.weightProj a v) (G.regularL g f*f) = 0
  have hw := d.weightProj_weight a v
  by_cases ha : a = 0
  · rw [ha] at hw ⊢
    exact eig_product sep g _ _ (Eigen.tangent sep hf.torus (rank.central _ hw))
  by_cases hv : d.weightProj a v = 0
  · rw [hv,map_zero]
    rfl
  have hs := (d.mem_signedRoots _).mpr (rank.support _ ha _ hv hw)
  have hsq := (rank.spaces hd).signed_square hs hw
  exact eig_product sep g _ 0 (by rw [h.zero red hsq,zero_smul])

end
end PhaseTwo.Span
