import CharTwo.LocalTorusHalf

/-!
# The order on the weights of a regular action

A contracted element preserves the lowest nonzero components and
raises the remaining terms. This gives a uniform unipotence proof
using the spanning theorem for two-powers.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice Symbol Polynomial
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
    {π : Action K (G.Point K) V} {η i j : Lattice r} {g : G.Point K} {x : V}

theorem reverse_pair (i η : Lattice r) : Lattice.pair i (-η) = -Lattice.pair i η := by
  simp only [Lattice.pair,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

variable [Infinite K] (s : T.testWeights.Split π)

theorem indices_finite [Module.Finite K V] :
    ∃ S : Finset (Lattice r), ∀ i, ∀ x : V, s.proj i x ≠ 0 → i ∈ S := by
  classical
  let b := Module.finBasis K V
  refine ⟨Finset.univ.biUnion fun j => s.support (b j),fun i x hx => ?_⟩
  by_contra hn
  apply hx
  rw [← b.sum_repr x,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hh : s.proj i (b j) = 0 :=
    s.zero_outside fun h => hn (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩)
  rw [map_smul,hh,smul_zero]

def Orders (η : Lattice r) : Prop :=
  ∀ i j, ∀ x y : V, s.proj i x ≠ 0 → s.proj j y ≠ 0 →
    Lattice.pair i η = Lattice.pair j η → i = j

def Floor (η : Lattice r) (x : V) (i : Lattice r) : Prop :=
  ∀ j, Lattice.pair j η < Lattice.pair i η → s.proj j x = 0

theorem floor_exists (hx : x ≠ 0) (η : Lattice r) :
    ∃ i, s.proj i x ≠ 0 ∧ T.Floor s η x i := by
  classical
  let I := (s.support x).filter fun i => s.proj i x ≠ 0
  have hm (i) : i ∈ I ↔ s.proj i x ≠ 0 := Finset.mem_filter.trans
    ⟨fun h => h.2,fun h => ⟨by_contra (fun hn => h (s.zero_outside hn)),h⟩⟩
  obtain ⟨j,hj⟩ := s.exists_proj hx
  obtain ⟨i,hi,hl⟩ := I.exists_min_image (fun i => Lattice.pair i η) ⟨j,(hm _).mpr hj⟩
  exact ⟨i,(hm _).mp hi,fun j h => by_contra fun hn => h.not_ge (hl _ ((hm _).mpr hn))⟩

theorem shift_proj (η : Lattice r) (z : Kˣ) (j : Lattice r) (x : V) :
    s.proj j (π (T.τ (cocharacter η z)) x) = (↑(z ^ Lattice.pair j η) : K) • s.proj j x := by
  have h := s.torus_proj (t := T.τ (cocharacter η z)) ⟨_,rfl⟩ j x
  change _ = T.χ j _ • _ at h
  rwa [T.χ_apply,character_pair] at h

variable (reg : Flag.RegularCoefficients π)
include reg

theorem rising_strict (hg : g ∈ T.rising η) (hx : x ∈ T.testWeights.eig π i)
    (hj : Lattice.pair j η ≤ Lattice.pair i η) : s.proj j (π g x - x) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro e
  obtain ⟨a,ha⟩ := reg (e.comp (s.proj j)) x
  obtain ⟨p,hp,ep⟩ := (show T.Collapses η g from hg) a
  have h0 : G.ε a = e (s.proj j x) := by
    have h := ha 1
    rw [Point.one_eval,Algebra.algebraMap_self_apply,map_one,one_apply_eq_self] at h
    exact h
  apply poly_nonpositive (p-C (G.ε a)) _ hj (by rw [eval_sub,hp,eval_C,sub_self])
  intro z
  have he := T.test_eig_iff.mp hx (cocharacter η z)
  rw [character_pair] at he
  have e1 : (↑(z ^ Lattice.pair i η) : K) • (π (T.flow η z g) x - x) =
      π (T.τ (cocharacter η z)) (π g x - x) := by
    rw [smul_sub,← map_smul,← he,map_sub,← mul_apply_eq_comp,← map_mul,T.flow_eq,
      inv_mul_cancel_right,map_mul,mul_apply_eq_comp]
  rw [eval_sub,ep,eval_C,ha,LinearMap.comp_apply,h0,← map_sub,← map_sub,← smul_eq_mul,
    ← map_smul,← map_smul,e1,T.shift_proj s,map_smul,smul_eq_mul]

theorem rising_floor (hg : g ∈ T.rising η) (hx : T.Floor s η x i)
    (hj : Lattice.pair j η ≤ Lattice.pair i η) : s.proj j (π g x) = s.proj j x := by
  apply sub_eq_zero.mp
  rw [← map_sub,← s.sum_proj x,map_sum,← Finset.sum_sub_distrib,map_sum]
  apply Finset.sum_eq_zero
  intro l _
  rcases le_or_gt (Lattice.pair i η) (Lattice.pair l η) with h|h
  · exact T.rising_strict s reg hg (s.weight_proj _ _) (hj.trans h)
  rw [hx l h,map_zero,sub_self,map_zero]

theorem half_floor (hg : g ∈ T.half η) (hx : T.Floor s η x i) : T.Floor s η (π g x) i := by
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp hg
  intro j hj
  rw [map_mul,mul_apply_eq_comp,s.torus_proj (t := t) ht,T.rising_floor s reg hu hx hj.le,
    hx j hj,smul_zero]

include s in
theorem rising_eigen (hg : g ∈ T.rising η) (hn : x ≠ 0) {c : K} (he : π g x = c • x) :
    c = 1 := by
  obtain ⟨i,hi,hx⟩ := T.floor_exists s hn η
  have h := T.rising_floor s reg hg hx (j := i) le_rfl
  rw [he,map_smul] at h
  exact smul_left_injective K hi (h.trans (one_smul K _).symm)

omit [Infinite K] in
theorem rising_power [IsAlgClosed K] [CharP K 2] [Module.Finite K V] (hg : g ∈ T.rising η) :
    π (g^(2^(Module.finrank K V) : ℕ)) = 1 := by
  let k := Module.finrank K V
  have hle : ⊤ ≤ (π (g^(2^k : ℕ))).eigenspace 1 := by
    apply (power_eigen_span (π g) k Nat.lt_two_pow_self.le).trans
    refine Submodule.span_le.mpr ?_
    rintro x ⟨a,ha⟩
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← map_pow] at ha
    by_cases hx : x = 0
    · rw [hx,map_zero,smul_zero]
    rw [T.rising_eigen (T.split_regular reg) reg ((T.rising η).pow_mem hg _) hx ha] at ha
    exact ha
  exact LinearMap.ext fun x => (Module.End.mem_eigenspace_iff.mp
    (hle (show x ∈ (⊤ : Submodule K V) from Submodule.mem_top))).trans (one_smul K x)

omit reg [Infinite K] in
theorem rising_unipotent [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    (hg : g ∈ T.rising η) : ∃ k : ℕ, g^(2^k : ℕ) = 1 := by
  obtain ⟨W,ρ,hW,reg,hi⟩ := G.finite_faithful
  exact ⟨Module.finrank K W,hi ((T.rising_power reg hg).trans
    (map_one ρ).symm)⟩

end
end CharTwo.AffineGroup.Torus
