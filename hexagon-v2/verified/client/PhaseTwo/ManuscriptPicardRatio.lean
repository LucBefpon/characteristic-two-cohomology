import PhaseTwo.ManuscriptPicardPoly

/-!
# Comparing a multiderivation with a nowhere vanishing determinant
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical
open Module CharTwo CharTwo.AffineGroup.OrbitRank
open _root_.PhaseTwo.ManuscriptVolume _root_.PhaseTwo.OrbitFieldGradedLocal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K R A ι : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {p : R →ₐ[K] K} {f : R →ₐ[K] A}

variable {J : (ι → R) → A} [Fintype ι]

structure Frame (f : R →ₐ[K] A) (J : (ι → R) → A) : Prop extends Along f J where
  dimension : ∀ g : A →ₐ[K] K, finrank K (tangentSpace (g.comp f)) = Fintype.card ι
  nonvanishing : ∀ g : A →ₐ[K] K, ∃ s, g (J s) ≠ 0

namespace Frame

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

omit [IsDomain A] in
theorem spans (h : Frame f J) : (1 : A) ∈ Ideal.span (Set.range J) := by
  suffices hr : (1 : A) ∈ (Ideal.span (Set.range J)).radical by
    obtain ⟨n,hn⟩ := hr
    rwa [one_pow] at hn
  rw [← Vertex.vanishes_iff_radical K]
  intro g hg
  obtain ⟨s,hs⟩ := h.nonvanishing g
  exact (hs (hg (Ideal.subset_span (Set.mem_range_self s)))).elim

theorem somewhere (h : Frame f J) : ∃ s, J s ≠ 0 := by
  by_contra! hz
  have hb : Ideal.span (Set.range J) ≤ (⊥ : Ideal A) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact hz s
  exact one_ne_zero (hb h.spans : (1 : A) = 0)

variable [Algebra.FiniteType K R]

theorem ratio (h : Frame f J) (W : poly K ι R) : ∃ a : A, ∀ t, f (W.val t) = a * J t := by
  obtain ⟨s,hs⟩ := h.somewhere
  have he (t : ι → R) : J s * f (W.val t) = J t * f (W.val s) := by
    apply sub_eq_zero.mp
    apply IsNilpotent.eq_zero
    apply (Vertex.vanishes_iff_radical K ⊥ _).mp
    intro g _
    let := finite_tangent (g.comp f)
    rw [map_sub,map_mul,map_mul,mul_comm (g (J t))]
    exact sub_eq_zero.mpr ((h.point g).compare (poly_at W (g.comp f)) (h.dimension g) s t)
  have hd (z : A) (hz : z ∈ Ideal.span (Set.range J)) : J s ∣ z * f (W.val s) := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t,rfl⟩ := hz
      exact ⟨_,(he t).symm⟩
    | zero => rw [zero_mul]; exact dvd_zero _
    | add x y _ _ hx hy => rw [add_mul]; exact dvd_add hx hy
    | smul c x _ hx => rw [smul_eq_mul,mul_assoc]; exact dvd_mul_of_dvd_right hx _
  obtain ⟨a,ha⟩ := hd 1 h.spans
  rw [one_mul] at ha
  refine ⟨a,fun t => mul_left_cancel₀ hs ?_⟩
  rw [he,ha]
  ring

end Frame

end PhaseTwo.ManuscriptPicard
