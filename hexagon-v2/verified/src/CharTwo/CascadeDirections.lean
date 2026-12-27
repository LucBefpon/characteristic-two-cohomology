import CharTwo.CascadeRank
import CharTwo.ArcOrdinary
import CharTwo.LocalAd

/-! # Two different nullcone directions from opposite cocharacter weights -/
namespace CharTwo
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A V ι : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V]

theorem minor_of_eigenvalues (b : Module.Basis ι K V) (T : V →ₗ[K] V)
    {a c : K} {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : a ≠ c) (tx : T x = a • x) (ty : T y = c • y) :
    ∃ i j, b.repr x i * b.repr y j ≠ b.repr x j * b.repr y i := by
  by_contra! he
  have hn : ∃ i, b.repr x i ≠ 0 := by
    by_contra! hz
    apply hx
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext hz
  obtain ⟨i,hi⟩ := hn
  have hr : b.repr x i • y = b.repr y i • x := by
    apply b.repr.injective
    rw [map_smul,map_smul]
    ext j
    rw [Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,he i j,mul_comm]
  have hnz := smul_ne_zero hi hy
  apply h
  apply smul_left_injective K hnz
  calc
    a • (b.repr x i • y) = T (b.repr x i • y) := by rw [hr,map_smul,tx,smul_comm]
    _ = c • (b.repr x i • y) := by rw [map_smul,ty,smul_comm]

theorem different_squares (K : Type) [Field K] [Infinite K] :
    ∃ z : Kˣ, ((z⁻¹ : Kˣ) : K)^2 ≠ (z : K)^2 := by
  by_contra! he
  have h : (4 : ℤ) = 0 := by
    apply powers_separate (K := K)
    intro z
    have hh : (z⁻¹)^2 = z^2 := Units.ext (by
      rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,he])
    rw [show (4 : ℤ) = ((2:ℕ):ℤ) + ((2:ℕ):ℤ) from rfl,zpow_add,zpow_natCast]
    nth_rw 1 [← hh]
    rw [inv_pow,inv_mul_cancel]
  contradiction

namespace AffineGroup
variable {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace Flag.Data
theorem Expansion.degree_w (e : d.Expansion) (hw : d.InvolutiveLongest) (x : F.P) :
    d.degree (d.w₀ x) = -d.degree x := by
  have he := congrArg (fun a => Lattice.pair a d.η) (e x)
  rw [sub_pair,sum_pair] at he
  have hsum : ∑ b ∈ d.cascade, Lattice.pair (Lattice.pair x (d.coroot b) • b) d.η =
      2 * d.degree x := by
    rw [d.degree_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [smul_pair,show Lattice.pair b d.η = 2 from e.degree_root hw b hb,mul_comm]
  rw [hsum] at he
  change d.degree x - d.degree (d.w₀ x) = 2 * d.degree x at he
  omega

theorem Representative.reverse_eta [Infinite K] (w : d.Representative)
    (e : d.Expansion) (z : Kˣ) :
    F.T.τ (cocharacter d.η z) * w.n = w.n * (F.T.τ (cocharacter d.η z))⁻¹ := by
  obtain ⟨u,hu,he⟩ := w.acts (cocharacter d.η z)
  have hi : u = (cocharacter d.η z)⁻¹ := by
    apply character_separates_points
    intro a
    rw [← he a,character_pair,character_inv,character_pair,
      show Lattice.pair (d.w₀ a) d.η = -Lattice.pair a d.η from e.degree_w w.involutive a,zpow_neg]
  rw [hi,map_inv, mul_assoc] at hu
  rw [← hu,mul_inv_cancel_left]

end Flag.Data

namespace Arc
variable [Infinite K] {c : G.Arc K}

omit [Infinite K] in
theorem Scales.localAd_eta (sc : c.Scales d) (z : Kˣ) :
    localAd (F.T.τ (cocharacter d.η z))⁻¹ c.tangent = (z : K)^2 • c.tangent := by
  rw [localAd,inv_inv,sc z]

theorem Scales.directions [CharP K 2] [Algebra.FiniteType K A] (sc : c.Scales d)
    (w : d.Representative) (e : d.Expansion) (ht : c.tangent ≠ 0) :
    Vertex.TwoDirections G.polyD := by
  obtain ⟨z,hz⟩ := different_squares K
  let g := F.T.τ (cocharacter d.η z)
  have h₁ : localAd g c.tangent = ((z⁻¹ : Kˣ) : K)^2 • c.tangent := by
    have he : cocharacter d.η z⁻¹ = (cocharacter d.η z)⁻¹ := funext fun _ => inv_zpow _ _
    have hh := sc.localAd_eta z⁻¹
    rwa [he,map_inv,inv_inv] at hh
  have h₂ : localAd g (localAd w.n c.tangent) = (z : K)^2 • localAd w.n c.tangent := by
    rw [← localAd_mul,w.reverse_eta e z,localAd_mul,sc.localAd_eta,map_smul]
  have hy : localAd w.n c.tangent ≠ 0 := (map_ne_zero_iff _ (localAdEquiv w.n).injective).mpr ht
  refine ⟨_,_,G.poly_zeroOf _ c.tangent_rsq,G.poly_zeroOf (localAd w.n c.tangent) ?_,
    minor_of_eigenvalues G.lieBasis (localAd g) ht hy hz h₁ h₂⟩
  rw [localAd_sq,c.tangent_rsq,map_zero]

end Arc
end AffineGroup
end
end CharTwo
