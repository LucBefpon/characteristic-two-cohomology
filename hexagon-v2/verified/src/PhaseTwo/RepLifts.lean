import PhaseTwo.RepLevi

/-!
# Conjugacy of involutory lifts of one normalizer action

The ratio of the two lifts is toral. The torus has unique square roots
on geometric points in characteristic two. The square root of the ratio
therefore conjugates one lift to the other.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem torus_square_injective {r : ℕ} (T : G.Torus r)
    {x y : G.Point K} (hx : x ∈ T.τ.range) (hy : y ∈ T.τ.range)
    (he : x ^ 2 = y ^ 2) : x = y := by
  have hc : Commute x y := by
    obtain ⟨t,rfl⟩ := hx
    obtain ⟨u,rfl⟩ := hy
    exact (show T.τ t * T.τ u = T.τ u * T.τ t by rw [← map_mul,mul_comm,map_mul])
  apply mul_inv_eq_one.mp
  apply T.no_unipotent (T.τ.range.mul_mem hx (T.τ.range.inv_mem hy))
  refine ⟨1,?_⟩
  rw [pow_one,hc.inv_right.mul_pow,inv_pow,he,mul_inv_cancel]

theorem conjugate_lifts_by_torus (red : G.Reductive) (d : F.Data)
    {n m : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hm : F.Implements m w.toLinearMap) (hi : n⁻¹ = n) (hj : m⁻¹ = m) :
    ∃ s ∈ F.T.τ.range, s * m * s⁻¹ = n := by
  have ht := normalizer_compare red d hn hm
  obtain ⟨s,hs,hpow⟩ := F.T.pow_surjective (M := 2) (by decide) ht
  have h₁ : m⁻¹ * s * m ∈ F.T.τ.range := by
    obtain ⟨t,rfl⟩ := hs
    obtain ⟨u,he,_⟩ := hm t
    exact ⟨u,he.symm⟩
  have h₂ : m⁻¹ * s * m = s⁻¹ := by
    apply torus_square_injective F.T h₁ (F.T.τ.range.inv_mem hs)
    rw [← conjugate_at m s,← map_pow,inv_pow,hpow,conjugate_at,mul_inv_rev,inv_inv,hi,
      mul_assoc,mul_assoc,inv_mul_cancel,mul_one,hj]
  have h₃ : s * m = m * s⁻¹ := by
    have h := congrArg (m * ·) h₂
    rwa [mul_assoc m⁻¹,mul_inv_cancel_left] at h
  refine ⟨s,hs,?_⟩
  calc
    s * m * s⁻¹ = s * (m * s⁻¹) := mul_assoc _ _ _
    _ = s * (s * m) := congrArg (s * ·) h₃.symm
    _ = n := by rw [← mul_assoc,← sq,hpow,inv_mul_cancel_right]

theorem conjugate_lifts (red : G.Reductive) (d : F.Data)
    {n m : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hm : F.Implements m w.toLinearMap) (hi : n⁻¹ = n) (hj : m⁻¹ = m) :
    IsConj n m := by
  obtain ⟨s,_,he⟩ := conjugate_lifts_by_torus red d hn hm hi hj
  exact (isConj_iff.mpr ⟨s,he⟩).symm

theorem cascade_implements (red : G.Reductive) (r : d.CascadeParameters) :
    F.Implements r.n d.w₀.toLinearMap := by
  let := red.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨p,hs,he⟩ := r.extend red
  rw [← (r.realizes he).1]
  exact hs.longest rank.central

theorem conjugate_cascade (red : G.Reductive) (r : d.CascadeParameters)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : n⁻¹ = n) (hw : ∀ a ∈ d.roots, w a = -a) : IsConj n r.n := by
  have hl : F.Longest w := (d.longest_iff_signs red w).mpr
    ⟨⟨_,hn⟩,fun a ha => by rw [hw a ha,neg_neg]; exact ha⟩
  have he := Longest.unique red hl d.longest
  subst w
  obtain ⟨hr,_⟩ := r.manuscript red
  exact conjugate_lifts red d hn (cascade_implements red r) hi
    (inv_eq_of_mul_eq_one_right (by rwa [← sq]))

end PhaseTwo.Rep
