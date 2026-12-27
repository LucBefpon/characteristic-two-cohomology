import CharTwo.SymbolOrbitCoefficients

/-!
# Limits of projective orbits along equivariant paths

The highest nonzero coefficient defines a limit at infinity on the
cone over a projective orbit. Every linear functional witnesses this
limit by a polynomial in the reciprocal parameter.
-/
namespace CharTwo.AffineGroup
open Point CharTwo.Lattice Symbol Polynomial
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {π : Action K (G.Point K) V} {i a : F.P} {x y : V} {P : G.Point K[X]}

def InOrbit (π : Action K (G.Point K) V) (x y : V) : Prop :=
  ∃ g : G.Point K, ∃ c : K, y = c • π g x

def OrbitLimit (π : Action K (G.Point K) V) (x y : V) : Prop :=
  ∃ (g : Kˣ → G.Point K) (c : Kˣ → K), ∀ e : V →ₗ[K] K,
    ∃ p : K[X], p.eval 0 = e y ∧ ∀ z : Kˣ, p.eval (z : K) = c z * e (π (g z) x)

omit [Infinite K] in
theorem InOrbit.refl (π : Action K (G.Point K) V) (x : V) : InOrbit π x x :=
  ⟨1,1,by rw [map_one,one_apply_eq_self,one_smul]⟩

omit [Infinite K] in
theorem OrbitLimit.trans (h : InOrbit π x y) {v : V} (k : OrbitLimit π y v) : OrbitLimit π x v := by
  obtain ⟨g,c,rfl⟩ := h
  obtain ⟨u,b,hb⟩ := k
  refine ⟨fun t => u t*g,fun t => b t * c,fun e => ?_⟩
  obtain ⟨p,hp,he⟩ := hb e
  exact ⟨p,hp,fun t => by rw [he,map_mul,mul_apply_eq_comp,map_smul,map_smul,smul_eq_mul,mul_assoc]⟩

namespace Flag.Path.Scaled
variable (s : d.weights.Split π) (reg : RegularCoefficients π)
    (h : Scaled F a P) (ha : a ≠ 0) (hx : x ∈ d.weights.eig π i)

structure Top (s : d.weights.Split π) (i a : F.P) (P : G.Point K[X]) (x : V) (m : ℕ) : Prop where
  nonzero : component s i a P x m ≠ 0
  maximal : ∀ n, m < n → component s i a P x n = 0

include reg h ha hx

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

end Flag.Path.Scaled
end
end CharTwo.AffineGroup
