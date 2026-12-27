import CharTwo.PrincipalMinor
import CharTwo.VertexDensePoints

/-!
# Descent from the product of the opposite unipotent radicals with T

The torus coordinate is unique. Its integral powers descend as soon
as the corresponding power has a regular matrix coefficient. This
gives the required section up to a power of the characteristic.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice Vertex Vertex.Family
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}

theorem Torus.no_unipotent {r : ℕ} (T : G.Torus r) {g : G.Point K} (ht : g ∈ T.τ.range)
    (hu : ∃ n : ℕ, g^(2^n : ℕ) = 1) : g = 1 := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨t,rfl⟩ := ht
  have h : t^(2^n : ℕ) = 1 := T.injective (by rw [map_pow,hn,map_one])
  have ht' : t = 1 := by
    funext i
    apply Units.ext
    apply iterateFrobenius_inj K 2 n
    change (t i : K)^(2^n : ℕ) = ((1 : Kˣ) : K)^(2^n : ℕ)
    rw [← Units.val_pow_eq_pow_val,← Pi.pow_apply,h,Units.val_one,one_pow]
    rfl
  rw [ht',map_one]

namespace Flag.Data.RootGroups.RootSpaces
variable [Infinite K] [Algebra.FiniteType K A] (h : p.RootSpaces)
include h

theorem triple_unique {u t v a s b : G.Point K}
    (hu : u ∈ F.U) (ht : t ∈ F.T.τ.range) (hv : v ∈ F.Uminus)
    (ha : a ∈ F.U) (hs : s ∈ F.T.τ.range) (hb : b ∈ F.Uminus)
    (he : u*t*v = a*s*b) : u = a ∧ t = s ∧ v = b := by
  have hu' : a⁻¹ * u ∈ F.U := h.upper_mul _ (unipotents_inv ha) _ hu
  have h₁ : a⁻¹*u ∈ F.T.τ.range := by
    rw [← F.opposite]
    refine ⟨hu'.1,?_⟩
    have eq : a⁻¹*u = s*b*v⁻¹*t⁻¹ := by
      rw [← mul_left_inj t,← mul_left_inj v,inv_mul_cancel_right,inv_mul_cancel_right,
        mul_assoc a⁻¹, mul_assoc a⁻¹, he,mul_assoc a,inv_mul_cancel_left]
    rw [eq]
    exact F.minus.mul_mem (F.minus.mul_mem (F.minus.mul_mem (F.torus_minus hs) hb.1)
      (F.minus.inv_mem hv.1)) (F.minus.inv_mem (F.torus_minus ht))
  have hua : a = u := inv_mul_eq_one.mp (F.T.no_unipotent h₁ hu'.2)
  subst a
  rw [mul_assoc,mul_assoc,mul_right_inj] at he
  have h₂ : s⁻¹*t = b*v⁻¹ := by
    rw [← mul_left_inj v,mul_assoc,he,inv_mul_cancel_left,inv_mul_cancel_right]
  have hst : s = t := inv_mul_eq_one.mp (F.T.no_unipotent (F.T.τ.range.mul_mem
    (F.T.τ.range.inv_mem hs) ht) (by rw [h₂];exact (h.lower_mul _ hb _ (unipotents_inv hv)).2))
  subst s
  exact ⟨rfl,rfl,mul_left_cancel he⟩

variable [IsAlgClosed K] [IsDomain A] [IsIntegrallyClosed A] (hc : F.T.SelfCentralizing)
include hc

theorem descend_power {x : A} {m : ℕ} {a : F.P} (hm : 0 < m)
    (hx : F.Minor (m • a) x) :
    ∃ (n : ℕ) (y : A), y^m = x^(2^n : ℕ) := by
  let I := ↥F.U × ↥F.T.τ.range × ↥F.Uminus
  let l : I → G.Point K := fun i => i.1.val
  let t : I → G.Point K := fun i => i.2.1.val
  let r : I → G.Point K := fun i => i.2.2.val
  let S := (pull l).range ⊔ (pull t).range ⊔ (pull r).range
  let : Algebra.FiniteType K S := (Subalgebra.fg_iff_finiteType _).mp
    (((range_fg (pull l)).sup (range_fg (pull t))).sup (range_fg (pull r)))
  let L := Family.lift l (show (pull l).range ≤ S from le_sup_left.trans le_sup_left)
  let T := Family.lift t (show (pull t).range ≤ S from le_sup_right.trans le_sup_left)
  let R := Family.lift r (show (pull r).range ≤ S from le_sup_right)
  let z := L*T*R
  have hz (i : I) : Point.extend (eval S i) z = l i * t i * r i := by
    simp only [z,L,T,R,map_mul,eval_lift]
  have hi : Function.Injective z.eval := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply h.dense_product hc
    intro u hu s hs v hv
    let i : I := (⟨u,hu⟩,⟨s,hs⟩,⟨v,hv⟩)
    have he := congrArg (eval S i) hf
    rw [map_zero,← Point.extend_eval,hz] at he
    exact he
  have hl (f : S →ₐ[K] K) : Point.extend f L ∈ F.U :=
    ⟨Family.closed F.positive.1.1 (fun i => i.1.property.1) f,
      Family.unipotent (fun i => i.1.property.2) f⟩
  have hr (f : S →ₐ[K] K) : Point.extend f R ∈ F.Uminus :=
    ⟨Family.closed F.negative.1.1 (fun i => i.2.2.property.1) f,
      Family.unipotent (fun i => i.2.2.property.2) f⟩
  have ht (f : S →ₐ[K] K) : Point.extend f T ∈ F.T.τ.range :=
    Family.closed F.T.closed (fun i => i.2.1.property) f
  let b := T.eval (F.T.charLift (-a))
  refine Fiber.integral_power z.eval hi (b := b) hm ?_ ?_
  · apply Subtype.ext
    funext i
    change eval S i (T.eval (F.T.charLift (-a)) ^ m) = eval S i (z.eval x)
    rw [map_pow,← Point.extend_eval,← Point.extend_eval,hz]
    obtain ⟨s,hs⟩ := MonoidHom.mem_range.mp i.2.1.property
    have he : Point.extend (eval S i) T = t i := rfl
    rw [he,← show F.T.τ s = t i from hs,hx.at_product i.1.property _ i.2.2.property,
      F.T.charLift_eval,← smul_neg,character_nsmul,Units.val_pow_eq_pow_val]
  intro f g he
  have eq : Point.extend f z = Point.extend g z := Point.ext he
  simp only [z,map_mul] at eq
  have e := (h.triple_unique (hl f) (ht f) (hr f) (hl g) (ht g) (hr g) eq).2.1
  exact congrArg (fun w : G.Point K => w.eval (F.T.charLift (-a))) e

theorem dyadic {m : ℕ} {a : F.P} (hm : 0 < m) (h₀ : F.Realized (m • a)) :
    ∃ n : ℕ, F.Realized ((2^n : ℕ) • a) := by
  obtain ⟨x,hx⟩ := h₀
  obtain ⟨n,y,hy⟩ := h.descend_power hc hm hx
  have hε : G.ε y ^ m = 1 := by rw [← map_pow,hy,map_pow,hx.norm,one_pow]
  have hn : G.ε y ≠ 0 := fun he => zero_ne_one (α := K) (by rwa [he,zero_pow hm.ne'] at hε)
  refine ⟨n,(G.ε y)⁻¹ • y,Flag.Minor.root hm ?_ ?_⟩
  · rw [smul_pow,inv_pow,hε,inv_one,one_smul,hy,smul_comm m]
    exact hx.pow _
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn]

end Flag.Data.RootGroups.RootSpaces
end
end CharTwo.AffineGroup
