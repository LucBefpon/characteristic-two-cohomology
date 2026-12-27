import PhaseTwo.ResidualIsogeny
import PhaseTwo.RepMoving
import PhaseTwo.RepFixedRoot

/-!
# The inverted torus of a normalizer involution

On the character lattice take the free image of 1−w. This construction
includes the possibly nonprimitive coroot in a single reflection.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [CharP K 2] [IsAlgClosed K] {r : ℕ} {T : G.Torus r} {θ : G.Hom G}

open _root_.PhaseTwo.Rep
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

variable [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n : G.Point K} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}

structure Anti (F : G.Flag) (w : F.P ≃ₗ[ℤ] F.P) (n : G.Point K)
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} (hs : Function.Surjective π) : Prop where
  kernel : ∀ a, π a = 0 ↔ w a = a
  inverse : ∀ t ∈ (subtorus F.T hs).τ.range, n⁻¹*t*n = t⁻¹
  difference : ∀ t ∈ F.T.τ.range, (n⁻¹*t*n)⁻¹*t ∈ (subtorus F.T hs).τ.range

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem anti_exists (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n) :
    ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π), Anti F w n hs := by
  let v := LinearEquiv.ofBijective (-w.toLinearMap)
    (show Function.Bijective (fun a => -w a) from ⟨fun _ _ h => w.injective (neg_injective h),
      fun a => ⟨w.symm (-a),by simp only [w.apply_symm_apply,neg_neg]⟩⟩)
  obtain ⟨s,π,hs,j,hj,he⟩ := norm_quotient v
  change ∀ a, j (π a) = a + -w a at he
  have hw := action_involutive hn hi
  refine ⟨s,π,hs,?_,?_,?_⟩
  · intro a
    rw [← hj.eq_iff,he,map_zero,← sub_eq_add_neg,sub_eq_zero,eq_comm]
  · rintro _ ⟨u,rfl⟩
    rw [subtorus_at]
    obtain ⟨x,hx,h⟩ := hn (pullPoints K π u)
    rw [hx,← map_inv]
    apply congrArg F.T.τ
    apply character_separates_points
    intro a
    have hwa := w.symm_apply_apply a
    rw [hw] at hwa
    have ht : π (w a) = -π a := hj (by rw [he,hwa,map_neg,he]; abel)
    rw [← h,LinearEquiv.coe_coe,character_inv,character_pull,character_pull,ht,character_neg]
  rintro _ ⟨u,rfl⟩
  obtain ⟨x,hx,h⟩ := hn u
  refine ⟨pullPoints K j u,?_⟩
  rw [subtorus_at,hx,← map_inv,← map_mul]
  apply congrArg F.T.τ
  apply character_separates_points
  intro a
  rw [character_pull,character_pull,he,character_add,character_neg,
    character_mul,character_inv,← h,mul_comm]
  rfl

end
end PhaseTwo.Residual
