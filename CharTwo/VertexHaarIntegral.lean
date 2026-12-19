import CharTwo.VertexHaarFinite

/-!
# Right translation invariance of a Haar operator

A square-linear operator commuting with left translations and having
square image gives a right integral on the first Frobenius kernel after
pullback by inversion and evaluation at the identity. Uniqueness of
that integral forces the operator to commute with every involution.
-/

noncomputable section
namespace CharTwo.AffineGroup.Cartier

set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A}

structure IsIntegral (G : AffineGroup K A) (I : Module.End K A) : Prop where
  semi : ∀ x y, I (x^2*y) = x^2 * I y
  left : ∀ g x, I (G.regularL g x) = G.regularL g (I x)
  square : ∀ x, I x ∈ squares K A

variable {I J : Module.End K A}

namespace IsIntegral

def atInv (G : AffineGroup K A) (I : Module.End K A) : A →ₗ[K] K :=
  G.ε.toLinearMap.comp (I.comp G.σ.toLinearMap)

theorem atInv_apply (x : A) : atInv G I x = G.ε (I (G.σ x)) := rfl

variable (hI : IsIntegral G I)

include hI

theorem kills_first {x : A} (hx : x ∈ G.firstIdeal) : atInv G I x = 0 := by
  have he (a : A) : atInv G I (a*x) = 0 := by
    change x ∈ Submodule.span A ((fun x : A => x^2) '' (G.m : Set A)) at hx
    induction hx using Submodule.span_induction generalizing a with
    | mem x hx =>
      obtain ⟨b,hb,rfl⟩ := hx
      change atInv _ _ (a * b^2) = _
      rw [mul_comm,atInv_apply,map_mul,map_pow,hI.semi,map_mul,map_pow,G.counit_inv,
        show G.ε b = 0 from hb,pow_two,zero_mul,zero_mul]
    | zero => rw [mul_zero,map_zero]
    | add x y _ _ ih ik => rw [mul_add,map_add,ih,ik,zero_add]
    | smul c x _ ih => rw [smul_eq_mul,← mul_assoc,ih]
  simpa using he 1

theorem descends : ∃ μ : G.First →ₗ[K] K, ∀ a, μ (G.π a) = atInv G I a := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective G.π.toLinearMap
    (LinearMap.range_eq_top.mpr G.π_surjective)
  refine ⟨(atInv G I).comp s,fun a => ?_⟩
  rw [LinearMap.comp_apply,← sub_eq_zero,← map_sub]
  apply hI.kills_first
  rw [← G.π_eq_zero,map_sub]
  exact sub_eq_zero.mpr (LinearMap.congr_fun hs (G.π a))

theorem conjugate_op (g : G.Point K) (hg : g*g = 1) :
    IsIntegral G ((G.regularR g).comp (I.comp (G.regularR g))) where
  semi x y := by
    change G.rightPull g (I (G.rightPull g (x^2*y))) = x^2 * G.rightPull g (I (G.rightPull g y))
    rw [map_mul,map_pow,hI.semi,map_mul,map_pow,← AlgHom.comp_apply (G.rightPull g),
      ← G.rightPull_mul,hg,G.rightPull_one]
    rfl
  left a x := by
    simp only [LinearMap.comp_apply,← G.commutesLR a g,hI.left]
  square x := map_mem_squares (G.rightPull g) (hI.square _)

theorem sub_scale (hJ : IsIntegral G J) (c : K) : IsIntegral G (I - c • J) where
  semi x y := by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,hI.semi,hJ.semi,mul_sub,mul_smul_comm]
  left g x := by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,hI.left,hJ.left,map_sub,map_smul]
  square x := (squares K A).sub_mem (hI.square x) ((squares K A).smul_mem (hJ.square x) c)

variable (sep : G.separating)
include sep

theorem atInv_coeff (x : A) :
    G.rightRegular.rep.coeff (atInv G I) x = G.σ (I (G.σ x)) := by
  apply sep
  intro g
  change (G.pointDual g).lin _ = g.eval _
  rw [Representation.coeff_eval,point_action,atInv_apply,G.regular_inv',hI.left,
    ← G.regular_one,G.regular_left,mul_one,← Point.inv_eval]
  rfl

theorem ext_zero (h : ∀ x, atInv G I x = 0) : I = 0 := by
  apply LinearMap.ext
  intro x
  apply sep
  intro g
  have he := h (G.σ (G.regularL g⁻¹ x))
  rw [atInv_apply,G.involutive,hI.left,← G.regular_one,G.regular_left,inv_inv,mul_one] at he
  rw [LinearMap.zero_apply,map_zero]
  exact he

variable [CharP K 2] [IsAlgClosed K]

theorem kills_field (v : G.lie) (x : A) : atInv G I (v.val.op x) = 0 := by
  have hop : v.val.op x = G.rightRegular.rep.action v.val x := by
    apply sep
    intro g
    change G.regular (v.val.op x) g = G.regular (field G v x) g
    rw [value sep,G.op_regular]
  rw [hop,← Representation.coeff_eval,hI.atInv_coeff sep]
  obtain ⟨z,hz⟩ := squares_root (fun k : K => IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2))
    (map_mem_squares G.σ (hI.square (G.σ x)))
  rw [← hz,pow_two,((mem_lie _).mp v.property),twice K]

theorem kills_first_field {μ : G.First →ₗ[K] K}
    (he : ∀ a, μ (G.π a) = atInv G I a) (v : G.firstGroup.lie) (x : G.First) :
    μ (v.val.op x) = 0 := by
  obtain ⟨a,rfl⟩ := G.π_surjective x
  let f := Dual.ofLin G.firstGroup μ
  change f.lin (v.val.op (G.π a)) = 0
  rw [← Dual.mul_via_op]
  change (G.firstInclusion.dual (f * v.val)).lin a = 0
  rw [map_mul,Dual.mul_via_op]
  change μ (G.π ((G.firstTangent v).val.op a)) = 0
  rw [he,hI.kills_field sep]


variable [Algebra.FiniteType K A]

omit hI in
theorem single_test : ∃ z : A, ∀ T : Module.End K A, IsIntegral G T → atInv G T z = 0 → T = 0 := by
  let := G.finite_first
  let p := G.firstGroup.parameters (G.lieBasis.map G.firstTangent.symm)
  obtain ⟨z,hz⟩ := G.π_surjective (p.mono Finset.univ)
  refine ⟨z, fun T hT ht => hT.ext_zero sep ?_⟩
  obtain ⟨μ,hμ⟩ := hT.descends
  have hm : μ (p.mono Finset.univ) = 0 := by rw [← hz,hμ,ht]
  intro x
  rw [← hμ]
  exact p.integral_zero G.square_zero_first (hT.kills_first_field sep hμ) hm _

theorem proportional (hi : I ≠ 0) (hJ : IsIntegral G J) : ∃ c : K, J = c • I := by
  obtain ⟨z,hz⟩ := single_test sep
  have hu : atInv G I z ≠ 0 := fun hh => hi (hz _ hI hh)
  refine ⟨atInv G J z / atInv G I z,sub_eq_zero.mp (hz _ (hJ.sub_scale hI _) ?_)⟩
  rw [atInv_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,smul_eq_mul]
  change atInv G J z - _ * atInv G I z = 0
  rw [div_mul_cancel₀ _ hu,sub_self]

/-- In characteristic two an involution acts trivially on the
at-most-one-dimensional space of right integrals. -/
theorem right_of_involution (g : G.Point K) (hg : g*g = 1) (x : A) :
    I (G.regularR g x) = G.regularR g (I x) := by
  by_cases hi : I = 0
  · rw [hi,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  obtain ⟨c,hc⟩ := hI.proportional sep hi (hI.conjugate_op g hg)
  have hr (y : A) : G.regularR g (G.regularR g y) = y := by
    rw [← mul_apply_eq_comp,← map_mul,hg,map_one,one_apply_eq_self]
  have he (y : A) : G.regularR g (I (G.regularR g y)) = c • I y := LinearMap.congr_fun hc y
  have hcc : (c^2 : K) • I = (1:K) • I := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.smul_apply,pow_two,mul_smul,← he,← map_smul,← he,hr,hr,one_smul]
  have hc1 : c = 1 := frobenius_inj K 2 (by
    rw [frobenius_def,frobenius_def,one_pow]
    exact smul_left_injective K hi hcc)
  rw [← hr (I (G.regularR g x)),he,hc1,one_smul]

end IsIntegral

end CharTwo.AffineGroup.Cartier
