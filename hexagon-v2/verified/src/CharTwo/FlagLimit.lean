import CharTwo.SymbolOrbitLimit
import CharTwo.SymbolTorusPolynomial

/-!
# Limits along a path before choosing any root datum

The coordinate argument of SymbolOrbitCoefficients and SymbolOrbitLimit
applies using the torus alone. In particular it also works when there
is no previously chosen positive system or coroot.
-/
namespace CharTwo.AffineGroup.Torus.Scaled
open Point CharTwo.Lattice Symbol Polynomial
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {r : ℕ} {T : G.Torus r}
    {π : Action K (G.Point K) V} {i a : Lattice r} {x : V} {P : G.Point K[X]}
    (s : T.testWeights.Split π) (reg : Flag.RegularCoefficients π)
    (h : T.Scaled a P) (ha : a ≠ 0) (hx : x ∈ T.testWeights.eig π i)

omit [Infinite K] in
theorem inverse (h : T.Scaled a P) : T.Scaled a P⁻¹ where
  center := by rw [map_inv,h.center,inv_one]
  scaling t x := by rw [map_inv,map_inv,← h.scaling,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]

def component (s : T.testWeights.Split π) (i a : Lattice r) (P : G.Point K[X]) (x : V) (n : ℕ) : V :=
  s.proj (ray i a n) (π (specializeAt 1 P) x)

include ha in
theorem finite : Set.Finite {n | component s i a P x n ≠ 0} := by
  apply ((s.support (π (specializeAt 1 P) x)).finite_toSet.preimage
    (ray_injective i ha).injOn).subset
  intro n hn
  by_contra hm
  exact hn (s.zero_outside hm)

include reg h ha hx

theorem coordinates (e : V →ₗ[K] K) :
    ∃ p : K[X], (∀ z : K, p.eval z = e (π (specializeAt z P) x)) ∧
      ∀ n : ℕ, e (component s i a P x n) = p.coeff n := by
  obtain ⟨b,hb⟩ := reg e x
  let p := P.eval b
  have he (z : K) : p.eval z = e (π (specializeAt z P) x) :=
    (specializeAt_eval P z b).symm.trans (hb _)
  refine ⟨p,he,fun n => ?_⟩
  rw [component,← T.extract_value,← extract_polynomial i ha n p]
  apply congrArg
  funext t
  have hu := h.scaling t 1
  rw [mul_one] at hu
  have ht : T.τ t * specializeAt 1 P =
      specializeAt (character a t : K) P * T.τ t := by rw [← hu,inv_mul_cancel_right]
  have hw : π (T.τ t) x = (character i t : K) • x :=
    (hx _ ⟨t,rfl⟩).trans (congrArg (· • x) (T.χ_apply _ _))
  rw [← mul_apply_eq_comp,← map_mul,ht,map_mul,mul_apply_eq_comp,hw,map_smul,map_smul,
    smul_eq_mul,he]

theorem initial : component s i a P x 0 = x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro e
  obtain ⟨p,hp,hq⟩ := coordinates s reg h ha hx e
  rw [map_sub,hq,coeff_zero_eq_eval_zero,hp,h.center,map_one,one_apply_eq_self,sub_self]

structure Top (s : T.testWeights.Split π) (i a : Lattice r) (P : G.Point K[X]) (x : V) (m : ℕ) : Prop where
  nonzero : component s i a P x m ≠ 0
  maximal : ∀ n, m < n → component s i a P x n = 0

theorem exists_top (hn : x ≠ 0) : ∃ m, Top s i a P x m := by
  let S := (finite (i := i) (x := x) (P := P) s ha).toFinset
  have hs (n : ℕ) : n ∈ S ↔ component s i a P x n ≠ 0 := Set.Finite.mem_toFinset _
  have h₀ : 0 ∈ S := (hs 0).mpr (by rw [initial s reg h ha hx];exact hn)
  let hu : S.Nonempty := ⟨0,h₀⟩
  exact ⟨S.max' hu,(hs _).mp (S.max'_mem hu),fun n h =>
    by_contra fun h₁ => h.not_ge (Finset.le_max' S n ((hs n).mpr h₁))⟩

theorem Top.limit {m : ℕ} (ht : Top s i a P x m) :
    OrbitLimit π x (component s i a P x m) := by
  refine ⟨fun z => specializeAt (↑(z⁻¹) : K) P,fun z => (z : K)^m,fun e => ?_⟩
  obtain ⟨p,hp,he⟩ := coordinates s reg h ha hx e
  have hd : p.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
    by rw [← he,ht.maximal n hn,map_zero]
  refine ⟨reflect m p,?_,fun z => ?_⟩
  · rw [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_le zero_le,tsub_zero,he]
  · let : Invertible (↑(z⁻¹) : K) := ⟨(z : K),z.val_inv,z.inv_val⟩
    have hr : (reflect m p).eval (z : K) * (↑(z⁻¹) : K)^m = p.eval (↑(z⁻¹) : K) :=
      eval₂_reflect_mul_pow (RingHom.id K) (↑(z⁻¹) : K) m p hd
    rw [← hp,← hr,mul_left_comm,← mul_pow,← Units.val_mul,mul_inv_cancel,Units.val_one,one_pow,mul_one]

theorem Top.constant (ht : Top s i a P x 0) (t : K) : π (specializeAt t P) x = x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro e
  obtain ⟨p,hp,he⟩ := coordinates s reg h ha hx e
  have hd : p.natDegree ≤ 0 := natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
    by rw [← he,ht.maximal n hn,map_zero]
  rw [map_sub,← hp,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),eval_C,
    ← he,initial s reg h ha hx,sub_self]

theorem eval_some (e : V →ₗ[K] K) {m : ℕ} (he : e (component s i a P x m) ≠ 0) :
    ∃ t, e (π (specializeAt t P) x) ≠ 0 := by
  obtain ⟨p,hp,hq⟩ := coordinates s reg h ha hx e
  by_contra! hz
  have h0 : p = 0 := Polynomial.funext fun t => by rw [hp,hz,eval_zero]
  exact he (by rw [hq,h0,coeff_zero])

theorem coeff_some (e : V →ₗ[K] K) {t : K} (he : e (π (specializeAt t P) x) ≠ 0) :
    ∃ m, e (component s i a P x m) ≠ 0 := by
  obtain ⟨p,hp,hq⟩ := coordinates s reg h ha hx e
  by_contra! hz
  apply he
  rw [← hp,eval_eq_sum_range]
  exact Finset.sum_eq_zero fun j _ => by rw [← hq,hz,zero_mul]

end
end CharTwo.AffineGroup.Torus.Scaled
