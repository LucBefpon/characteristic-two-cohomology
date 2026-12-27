import PhaseTwo.Residual
import PhaseTwo.RepRegular
import PhaseTwo.RepOrder
import PhaseTwo.RepFixedSum
import CharTwo.CentralRoots

/-!
# The two complementary tori

The fixed and inverted tori give a unique factorization on geometric
points. On character groups the restriction map is injective, with
cokernel killed by two. The integral distinction matters in this
characteristic.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 420000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] 
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}

structure Plus (F : G.Flag) (w : F.P ≃ₗ[ℤ] F.P) (n : G.Point K)
    {r : ℕ} {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r} (hρ : Function.Surjective ρ) : Prop where
  kernel : ∀ a, ρ a = 0 ↔ w a = -a
  fixed : (subtorus F.T hρ).τ.range = fixed_torus F n
  involutive : ∀ a, w (w a) = a

theorem plus_exists (hn : F.Implements n w.toLinearMap) (hi : n ^ 2 = 1) :
    ∃ (r : ℕ) (ρ : F.P →ₗ[ℤ] CharTwo.Lattice r) (hρ : Function.Surjective ρ),
      Plus F w n hρ := by
  have he := action_involutive hn (inv_eq_of_mul_eq_one_right (by rwa [← pow_two]))
  obtain ⟨r,ρ,hρ,hk,hp⟩ := fixed_quotient hn he
  exact ⟨r,ρ,hρ,hk,hp,fun a => by
    have h := w.symm_apply_apply a
    rwa [he] at h⟩

variable {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

omit [CharP K 2] [IsAlgClosed K] in
theorem Plus.restrict (p : Plus F w n hρ) (a : F.P) : ρ (w a) = ρ a := by
  rw [← sub_eq_zero,← map_sub,p.kernel,map_sub,p.involutive,neg_sub]

omit [CharP K 2] [IsAlgClosed K] in
theorem Plus.reverse (p : Plus F w n hρ) (h : Anti F w n hs) (a : F.P) :
    π (w a) = -π a := by
  rw [eq_neg_iff_add_eq_zero,← map_add,h.kernel,map_add,p.involutive,add_comm]

omit [CharP K 2] [IsAlgClosed K] in
theorem Plus.injective (p : Plus F w n hρ) (h : Anti F w n hs) :
    Function.Injective (ρ.prod π) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hp := (p.kernel a).mp (show ρ a = 0 from congrArg Prod.fst ha)
  have hm := (h.kernel a).mp (show π a = 0 from congrArg Prod.snd ha)
  have he : a = -a := hm.symm.trans hp
  funext i
  have hh : a i = -a i := congrFun he i
  change a i = 0
  omega

omit [CharP K 2] [IsAlgClosed K] in
theorem Plus.twice (p : Plus F w n hρ) (h : Anti F w n hs)
    (a : CharTwo.Lattice r) (b : CharTwo.Lattice s) :
    ∃ x, ρ x = a+a ∧ π x = b+b := by
  obtain ⟨u,rfl⟩ := hρ a
  obtain ⟨v,rfl⟩ := hs b
  refine ⟨u+w u+(v-w v),?_,?_⟩
  · rw [map_add,map_add,map_sub,p.restrict,p.restrict,sub_self,add_zero]
  · rw [map_add,map_add,map_sub,p.reverse h,p.reverse h,add_neg_cancel,zero_add,sub_neg_eq_add]

omit [CharP K 2] in
theorem Plus.product (p : Plus F w n hρ) (h : Anti F w n hs)
    {x : G.Point K} (hx : x ∈ F.T.τ.range) :
    ∃ (a : TorusPoints K r) (b : TorusPoints K s),
      x = (subtorus F.T hρ).τ a * (subtorus F.T hs).τ b := by
  obtain ⟨t,ht,he⟩ := (subtorus F.T hs).pow_surjective (M := 2) (by decide)
    (h.difference x hx)
  have htor : t ∈ F.T.τ.range := by
    obtain ⟨b,rfl⟩ := ht
    exact ⟨_,(subtorus_at F.T hs b).symm⟩
  have hfix : x*t⁻¹ ∈ (subtorus F.T hρ).τ.range := by
    rw [p.fixed]
    refine ⟨Subgroup.mul_mem _ hx (Subgroup.inv_mem _ htor),fixed_iff.mpr ?_⟩
    let y := conjugate n
    have hy : y.point t = t⁻¹ := (conjugate_at n t).trans (h.inverse t ht)
    have hxy : y.point x * t^2 = x := by rw [he,show y.point x = _ from conjugate_at n x,mul_inv_cancel_left]
    rw [← conjugate_at]
    change y.point (x*t⁻¹) = _
    rw [map_mul,map_inv,hy,inv_inv]
    exact (show x*t⁻¹ = y.point x * t from by
      conv_lhs => rw [← hxy,pow_two]
      group).symm
  obtain ⟨a,ha⟩ := hfix
  obtain ⟨b,hb⟩ := ht
  exact ⟨a,b,by rw [ha,hb,inv_mul_cancel_right]⟩

omit [IsAlgClosed K] in
theorem Plus.disjoint (p : Plus F w n hρ) (h : Anti F w n hs)
    {x : G.Point K} (hx : x ∈ (subtorus F.T hρ).τ.range)
    (ht : x ∈ (subtorus F.T hs).τ.range) : x = 1 := by
  rw [p.fixed] at hx
  have he := (fixed_iff.mp hx.2).symm.trans (h.inverse x ht)
  apply torus_square_injective F.T hx.1 (Subgroup.one_mem _)
  rw [one_pow,sq]
  exact (congrArg (x * ·) he).trans (mul_inv_cancel _)

end
end PhaseTwo.Residual

