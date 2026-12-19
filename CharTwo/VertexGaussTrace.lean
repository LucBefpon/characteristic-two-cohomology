import CharTwo.VertexReflectionStep

/-!
# Taking a first derivative through the rank-one Gauss formula

A section whose square on the positive cell agrees with an extremal
section has derivative whose square agrees with the reflected extremal
section. The reciprocal polynomial identity handles all characteristics
of the ambient root datum in characteristic two.
-/

noncomputable section
namespace CharTwo.AffineGroup

open CharTwo.Lattice Polynomial CharTwo.AffineGroup.Cartier
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}

omit [Infinite K] in
theorem squared_linear_term (p : K[X]) : (p^2).coeff 2 = p.coeff 1 ^ 2 := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * p.coeff j),
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,add_right_comm,mul_comm (p.coeff 0),CharTwo.add_self_eq_zero,zero_add,pow_two]

theorem reciprocal_square {p q : K[X]} (he : ∀ z : Kˣ, p.eval (z : K) ^ 2 =
    (z : K)^2 * q.eval (↑(z⁻¹) : K)) : p.coeff 1 ^ 2 = q.eval 0 := by
  have h (z : Kˣ) : (p^2).eval (z : K) = (↑(z ^ (2:ℤ)) : K) * q.eval (↑(z⁻¹) : K) := by
    rw [eval_pow,he,zpow_ofNat,Units.val_pow_eq_pow_val]
  have hd : (p^2).natDegree ≤ 2 := by
    by_cases hp : p^2 = 0
    · rw [hp,natDegree_zero]
      exact Nat.zero_le _
    have := poly_reciprocal_degree hp h
    omega
  have hr : reflect 2 (p^2) = q := by
    apply poly_units_ext
    intro z
    let y := z⁻¹
    let : Invertible (y : K) := ⟨(↑(y⁻¹) : K),y.inv_val,y.val_inv⟩
    have h' : (reflect 2 (p^2)).eval (↑(y⁻¹) : K) * (y : K) ^ 2 = (p^2).eval (y : K) :=
      eval₂_reflect_mul_pow (RingHom.id K) (y : K) 2 _ hd
    rw [h y,zpow_ofNat,Units.val_pow_eq_pow_val,show y⁻¹ = z from inv_inv z,mul_comm ((y:K)^2)] at h'
    exact mul_right_cancel₀ (pow_ne_zero 2 y.ne_zero) h'
  rw [← squared_linear_term,← coeff_zero_eq_eval_zero,← hr,coeff_reflect,revAt_le zero_le,tsub_zero]

namespace Flag.Data

variable (r : d.Root a)

omit [Infinite K] in
theorem Root.gauss_shift (ha : a ∈ d.roots) (z : Kˣ) :
    r.plus.u (z : K) * r.minus.u (↑(z⁻¹) : K) =
      r.n * r.plus.u (↑(z⁻¹) : K) * F.T.τ (cocharacter (d.coroot a) z⁻¹) := by
  let t := cocharacter (d.coroot a) z⁻¹
  have he := r.plus.scales t (z : K)
  have ht : (character a t : K) * (z : K) = (↑(z⁻¹) : K) := by
    unfold t
    rw [character_pair,(d.reflection _ ha).1,zpow_ofNat,Units.val_pow_eq_pow_val,pow_two,
      mul_assoc,show (↑(z⁻¹) : K) * z = 1 from z.inv_val,mul_one]
  rw [ht] at he
  rw [r.gauss,inv_inv,← mul_assoc,← mul_assoc,← mul_assoc,← r.plus.add,
    CharTwo.add_self_eq_zero,r.plus.zero,one_mul,mul_assoc,← he]
  simp only [t,mul_assoc,inv_mul_cancel,mul_one]

omit [Infinite K] in
theorem Root.gauss_action (ha : a ∈ d.roots) {y : A}
    (hy : Eigen F (-b) y) (hm : Lattice.pair b (d.coroot a) = 2)
    (hl : ∀ t, G.regularR (r.minus.u t) y = y) (z : Kˣ) :
    G.regularR (r.plus.u (z : K)) y =
      (z : K)^2 • G.regularR r.n (G.regularR (r.plus.u (↑(z⁻¹) : K)) y) := by
  calc
    _ = G.regularR (r.plus.u (z : K) * r.minus.u (↑(z⁻¹) : K)) y := by
      rw [map_mul,mul_apply_eq_comp,hl]
    _ = _ := by
      rw [r.gauss_shift ha,map_mul,mul_apply_eq_comp,hy,character_pair,neg_pair,hm,zpow_neg,
        inv_zpow,inv_inv,zpow_ofNat,Units.val_pow_eq_pow_val,map_smul,map_mul,mul_apply_eq_comp]

def CellSquare (F : G.Flag) (x y : A) : Prop :=
  ∀ u ∈ F.U, G.regular x u ^ 2 = G.regular y u

variable [Algebra.FiniteType K A]
theorem Root.gauss_derivative (sep : G.separating) {R : d.RootGroups} (h : R.RootSpaces)
    (ha : a ∈ d.roots) {x y : A} (hx : CellSquare F x y)
    (hy : Eigen F (-b) y) (hm : Lattice.pair b (d.coroot a) = 2)
    (hl : ∀ t, G.regularR (r.minus.u t) y = y) :
    CellSquare F (field G r.plus.vector x) (G.regularR r.n y) := by
  intro u hu
  let q := r.plus.path.eval (G.regularL (u*r.n)⁻¹ y)
  have he (t : K) : q.eval t = G.regular y (u*r.n*r.plus.u t) := by
    rw [show q = _ from rfl,← Point.specializeAt_eval,r.plus.path_at,
      ← G.regular_apply,G.regular_left,inv_inv]
  rw [parameter_value sep,regular_right,← mul_one (u*r.n),← r.plus.zero,← he]
  apply reciprocal_square
  intro z
  rw [← Point.specializeAt_eval,r.plus.path_at,← G.regular_apply,G.regular_left,inv_inv,
    hx _ (h.upper_mul _ hu _ (r.positive _)),← G.regular_right,r.gauss_action ha hy hm hl,
    map_smul,Pi.smul_apply,smul_eq_mul,he,G.regular_right,G.regular_right]

end Flag.Data
end CharTwo.AffineGroup
