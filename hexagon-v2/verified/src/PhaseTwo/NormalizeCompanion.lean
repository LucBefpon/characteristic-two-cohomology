import PhaseTwo.NormalizeOrbit

/-!
# Complementing an involution in a moving Levi

Suppose the longest Weyl transformation negates the roots. An arbitrary
involutory normalizer representative n has an involutory companion m
such that nm represents the longest transformation. Moreover m commutes
with every torus conjugate of n, including in the presence of a central
torus. Only a torus square root over the ground field is used.
-/
namespace PhaseTwo.Normalize
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B S R : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] {i : B →ₐ[K] S}

open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction S}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.Rep
variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Lattice
variable {n z : G.Point K}

def Negative (d : F.Data) : Prop := ∀ a ∈ d.signedRoots, d.w₀ a = -a

theorem longest_sum_fixed (red : G.Reductive) (hd : Negative d)
    (hn : F.Implements n w.toLinearMap) (hz : F.Implements z d.w₀.toLinearMap)
    (a : F.P) : w (a + d.w₀ a) = a + d.w₀ a := by
  apply d.reflections_fix _ ⟨_,normalizer_reflections red d hn⟩
  intro i hi
  have he : -d.w₀ i = i := by rw [hd i ((d.mem_signedRoots _).mpr (.inl hi)),neg_neg]
  have h := negative_pair hi hz (by rwa [he]) a
  rw [he,neg_pair] at h
  rw [add_pair]
  omega

theorem longest_commute (red : G.Reductive) (hd : Negative d)
    (hn : F.Implements n w.toLinearMap) (hz : F.Implements z d.w₀.toLinearMap) :
    w.toLinearMap * d.w₀.toLinearMap = d.w₀.toLinearMap * w.toLinearMap := by
  have h₁ : F.Implements (n*z) (d.w₀.trans w).toLinearMap := hn.mul hz
  have h₂ : F.Implements (z*n) (w.trans d.w₀).toLinearMap := hz.mul hn
  apply congrArg LinearEquiv.toLinearMap (sum_injective red d h₁ h₂ ?_)
  obtain ⟨rank,_⟩ := root_structure K G red F d
  change w (d.w₀ (∑ a ∈ d.roots, a)) = d.w₀ (w (∑ a ∈ d.roots, a))
  rw [map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hs : w a ∈ d.signedRoots := (d.mem_signedRoots _).mpr (moved_root rank.support ha hn)
  rw [hd a ((d.mem_signedRoots _).mpr (.inl ha)),hd _ hs,map_neg]

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem invert_root {t : G.Point K} (ht : t ∈ F.T.τ.range)
    (hn : F.Implements n w.toLinearMap) (he : n⁻¹ * t^2 * n = (t^2)⁻¹) :
    n⁻¹ * t * n = t⁻¹ := by
  apply torus_square_injective F.T (conjugated_torus hn ht) (F.T.τ.range.inv_mem ht)
  rw [← conjugate_at,← map_pow,conjugate_at,inv_pow,he]

theorem commuting_lift (red : G.Reductive) (hd : Negative d)
    (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    (hz : F.Implements z d.w₀.toLinearMap) (hj : z⁻¹ = z) :
    ∃ m : G.Point K, m⁻¹ = m ∧ Commute n m ∧ F.Implements (n*m) d.w₀.toLinearMap := by
  have h₁ : F.Implements (n*z) (d.w₀.trans w).toLinearMap := hn.mul hz
  have h₂ : F.Implements (z*n) (d.w₀.trans w).toLinearMap := by
    change F.Implements _ (w.toLinearMap * d.w₀.toLinearMap)
    rw [longest_commute red hd hn hz]
    exact hz.mul hn
  have hr : (n*z)^2 ∈ F.T.τ.range := by
    have h := normalizer_compare red d h₁ h₂
    rwa [mul_inv_rev,hi,hj,← sq] at h
  obtain ⟨t,ht,ht'⟩ := F.T.pow_surjective (M := 2) (by decide) hr
  have hn' : n⁻¹ * t * n = t⁻¹ := by
    apply invert_root ht hn
    rw [ht',← inv_pow,mul_inv_rev,hi,hj,sq,sq]
    conv_lhs => lhs; lhs; rw [← hi]
    rw [← mul_assoc,inv_mul_cancel_left]
    simp only [mul_assoc]
  have htq : (n*z)⁻¹ * t * (n*z) = t := by
    apply torus_square_injective F.T (conjugated_torus h₁ ht) ht
    rw [← conjugate_at,← map_pow,ht',conjugate_at,sq,inv_mul_cancel_left]
  have hc : Commute (n*z) t := (Subgroup.mem_centralizer_singleton_iff.mp
    (fixed_iff.mpr htq)).symm
  let m := (n*z)*t⁻¹
  have hm : m⁻¹ = m := by
    apply inv_eq_of_mul_eq_one_right
    rw [← sq,show m = _ from rfl,hc.inv_right.mul_pow,inv_pow,ht',mul_inv_cancel]
  have he : n⁻¹ * m * n = m := by
    conv_rhs => rw [← hm]
    change n⁻¹ * ((n*z)*t⁻¹) * n = ((n*z)*t⁻¹)⁻¹
    rw [← conjugate_at,map_mul,map_inv,conjugate_at,conjugate_at,hn',inv_inv,
      mul_inv_rev,inv_inv,inv_mul_cancel_left]
    have h : (n*z)⁻¹ = z*n := by rw [mul_inv_rev,hj,hi]
    rw [← h]
    exact hc.inv_left.eq
  have hn2 : n*n = 1 := inv_eq_iff_mul_eq_one.mp hi
  refine ⟨m,hm,(Subgroup.mem_centralizer_singleton_iff.mp (fixed_iff.mpr he)).symm,?_⟩
  dsimp only [m]
  rw [← mul_assoc,← mul_assoc,hn2,one_mul]
  exact implements_mul_torus hz (F.T.τ.range.inv_mem ht)

end
end PhaseTwo.Normalize
