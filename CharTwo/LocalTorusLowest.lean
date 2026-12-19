import CharTwo.LocalTorusOrbit

/-!
# The lowest weight as a projective limit

The cocharacter separates the finitely many weights, so its minimum
on a vector's support is a single torus character. Specializing the
rescaled vector gives that component both for the ambient group
and for each closed subgroup containing the torus.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice Symbol Polynomial
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
    {π : Action K (G.Point K) V} {η i : Lattice r} {x z : V}
    (s : T.testWeights.Split π)

theorem lowest_polynomial (ho : T.Orders s η) (hi : s.proj i x ≠ 0)
    (hx : T.Floor s η x i) (e : V →ₗ[K] K) :
    ∃ q : K[X], q.eval 0 = e (s.proj i x) ∧ ∀ u : Kˣ,
      q.eval (u : K) = (↑(u ^ (-Lattice.pair i η)) : K) * e (π (T.τ (cocharacter η u)) x) := by
  classical
  let d (j : Lattice r) := (Lattice.pair j η - Lattice.pair i η).toNat
  let I := (s.support x).filter (fun j => s.proj j x ≠ 0)
  have mem (j) : j ∈ I ↔ s.proj j x ≠ 0 := Finset.mem_filter.trans
    ⟨fun h => h.2,fun h => ⟨by_contra (fun hn => h (s.zero_outside hn)),h⟩⟩
  have he (j) (hj : j ∈ I) : Lattice.pair i η ≤ Lattice.pair j η :=
    le_of_not_gt fun h => (mem _ |>.mp hj) (hx _ h)
  refine ⟨∑ j ∈ I, X^(d j) * C (e (s.proj j x)),?_,fun u => ?_⟩
  · rw [eval_finsetSum,Finset.sum_eq_single_of_mem i ((mem i).mpr hi)]
    · simp only [d,sub_self,Int.toNat_zero,pow_zero,one_mul,eval_C]
    intro j hj hn
    have hl := lt_of_le_of_ne (he j hj) (fun h => hn (ho _ _ _ _ hi ((mem _).mp hj) h).symm)
    have hd : d j ≠ 0 := by dsimp only [d];omega
    rw [eval_mul,eval_pow,eval_X,zero_pow hd,zero_mul]
  · have hh : ∑ j ∈ I, s.proj j x = x := by
      rw [Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj =>
        by_contra fun h => hj ((mem _).mpr h)),s.sum_proj]
    conv_rhs => rw [← hh,map_sum,map_sum,Finset.mul_sum]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eval_mul,eval_pow,eval_X,eval_C,T.test_eig_iff.mp (s.weight_proj j x),
      character_pair,map_smul,smul_eq_mul,← mul_assoc,← Units.val_mul,← zpow_add,
      ← Units.val_pow_eq_pow_val,← zpow_natCast]
    rw [show (d j : ℤ) = Lattice.pair j η - Lattice.pair i η from
      Int.toNat_of_nonneg (sub_nonneg.mpr (he _ hj)),sub_eq_add_neg,add_comm]

theorem lowest_limit (ho : T.Orders s η) (hi : s.proj i x ≠ 0)
    (hx : T.Floor s η x i) : OrbitLimit π x (s.proj i x) :=
  ⟨fun u => T.τ (cocharacter η u),fun u => ↑(u ^ (-Lattice.pair i η)),
    T.lowest_polynomial s ho hi hx⟩

theorem lowest_in_subgroup (ho : T.Orders s η) (hi : s.proj i x ≠ 0)
    (hx : T.Floor s η x i) {H : Subgroup (G.Point K)} (ht : T.τ.range ≤ H) :
    OrbitLimit (π.comp (Hull.incl H).point) x (s.proj i x) := by
  refine ⟨fun u => Hull.member H (ht (show T.τ (cocharacter η u) ∈ T.τ.range from ⟨_,rfl⟩)),
    fun u => ↑(u ^ (-Lattice.pair i η)),fun e => ?_⟩
  obtain ⟨p,hp,he⟩ := T.lowest_polynomial s ho hi hx e
  exact ⟨p,hp,fun u => by rw [MonoidHom.comp_apply,Hull.incl_member,he]⟩

variable (reg : Flag.RegularCoefficients π)
include reg

theorem lowest_cell (hx : T.Floor s η x i) (hz : z ∈ T.testWeights.eig π i)
    {g : G.Point K} {c : K} (hg : g ∈ T.cell η) (he : x = c • π g z) :
    ∃ b ∈ T.half η, ∃ d : K, x = d • π b z := by
  obtain ⟨p,hp,q,hq,rfl⟩ := hg
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp hq
  have h : c • π u z = π (p*t)⁻¹ x := by
    rw [he,map_smul,← mul_apply_eq_comp,← map_mul]
    simp only [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  have hpt := (T.half η).mul_mem hp (T.torus_half _ ht)
  have hf := T.half_floor s reg ((T.half η).inv_mem hpt) hx
  have hu' : c • π u z = c • z := by
    apply sub_eq_zero.mp
    apply s.zero_of_proj
    intro j
    rcases lt_or_ge (Lattice.pair j η) (Lattice.pair i η) with hl|hl
    · rw [map_sub,h,hf j hl,map_smul,s.proj_other (fun e => hl.ne (congrArg
        (fun a => Lattice.pair a η) e)) hz,smul_zero,sub_self]
    rw [← smul_sub,map_smul,T.rising_strict s reg hu hz
      (by rw [reverse_pair,reverse_pair];omega),smul_zero]
  exact ⟨p*t,hpt,c,by
    rw [← map_smul,← hu',h,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]⟩

end
end CharTwo.AffineGroup.Torus
