import PhaseTwo.ManuscriptSpringerDimension

/-!
# Conjugation invariance of the trace fibre and its rank test
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open OrbitRank

theorem traces_conj {x : G.Point B} (h : TraceFiber x) (g : G.Point B) :
    TraceFiber (g*x*g⁻¹) := by
  intro V _ _ ρ ι _ _ d
  rw [map_mul,map_mul,Matrix.trace_mul_comm,← Matrix.mul_assoc,← map_mul,inv_mul_cancel,
    map_one,Matrix.one_mul]
  exact h V ρ ι d

theorem pull_mem (g : G.Point K) {a : A} (ha : a ∈ traceIdeal G) :
    (conjugate g).pull a ∈ traceIdeal G := by
  let Q := A ⧸ traceIdeal G
  let x : G.Point Q := ⟨Ideal.Quotient.mkₐ K _⟩
  have hx : TraceFiber x := (traceIdeal_iff x).mp (fun b hb =>
    Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  have hy : TraceFiber ((conjugate g).point x) := by
    rw [conjugate_point]
    simpa using traces_conj hx (base Q g)⁻¹
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((traceIdeal_iff _).mpr hy ha)

theorem on_span {y : A →ₐ[K] K} (v : tangentSpace y)
    (h : Ideal.span (Set.range χ) ≤ RingHom.ker y) (hv : gradient χ y v = 0)
    {a : A} (ha : a ∈ Ideal.span (Set.range χ)) : v.val a = 0 := by
  induction ha using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i,rfl⟩ := ht
    exact congrFun hv i
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | smul c a ha h' =>
    change v.val (c*a) = 0
    rw [v.property, h',RingHom.mem_ker.mp (h ha),mul_zero,zero_mul,add_zero]

theorem full_conj (he : Ideal.span (Set.range χ) = traceIdeal G)
    {x : G.Point K} (hx : TraceFiber x) (hr : FullRank χ x.eval) (g : G.Point K) :
    FullRank χ (g*x*g⁻¹).eval := by
  let f := (conjugate g⁻¹).pull
  have heval : (g*x*g⁻¹).eval = x.eval.comp f := by
    change _ = ((conjugate g⁻¹).point x).eval
    rw [conjugate_point,show base K g⁻¹ = g⁻¹ from rfl,inv_inv]
  have hy : Ideal.span (Set.range χ) ≤ RingHom.ker (x.eval.comp f) := by
    rw [he,←heval]
    exact (traceIdeal_iff _).mpr (traces_conj hx g)
  rw [heval]
  have h : Function.Surjective (gradient χ x.eval) := by
    intro c
    obtain ⟨v,hv⟩ := hr c
    exact ⟨v,funext hv⟩
  obtain ⟨s,hs⟩ := (gradient χ x.eval).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  let t := (differential f x.eval).comp s
  let u := (gradient χ (x.eval.comp f)).comp t
  have hi : Function.Injective u := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    rw [← LinearMap.id_apply (R := K) c,← hs]
    funext i
    have ha : (conjugate g).pull (χ i) ∈ Ideal.span (Set.range χ) := by
      rw [he]
      apply pull_mem
      rw [←he]
      exact Ideal.subset_span (Set.mem_range_self i)
    have hh := on_span (t c) hy hc ha
    change (s c).val (((conjugate g⁻¹).pull.comp (conjugate g).pull) (χ i)) = 0 at hh
    rw [← conjugate_mul,inv_mul_cancel,conjugate_one] at hh
    exact hh
  intro c
  obtain ⟨b,hb⟩ := LinearMap.surjective_of_injective hi c
  exact ⟨t b,fun i => congrFun hb i⟩

end
end PhaseTwo.ManuscriptSpringer
