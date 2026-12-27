import PhaseTwo.RepRegular

/-!
# Detecting the normalizer action from one highest vector

For a point in B n B the action on a fixed regular highest vector has a
unique weight of least height. It is the translate of the highest weight
by n. This identifies the lattice automorphism of the cell, and detects
membership in B from the resulting weight.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def LowestAt (d : F.Data) (x : A) (i : F.P) : Prop :=
  d.regular_split.proj i x ≠ 0 ∧
    ∀ j, j ≠ i → d.height j ≤ d.height i → d.regular_split.proj j x = 0

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem LowestAt.unique {x : A} {i j : F.P} (h : LowestAt d x i) (k : LowestAt d x j) :
    i = j := by
  by_contra he
  rcases le_total (d.height i) (d.height j) with hl|hl
  · exact h.1 (k.2 _ he hl)
  exact k.1 (h.2 _ (Ne.symm he) hl)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem LowestAt.pure {x : A} {i : F.P} (h : LowestAt d x i)
    (k : ∀ j, d.height i < d.height j → d.regular_split.proj j x = 0) :
    x ∈ d.weights.eig G.regularL i := by
  have hx : x = d.regular_split.proj i x := by
    apply sub_eq_zero.mp
    apply d.regular_split.zero_of_proj
    intro j
    rw [map_sub]
    by_cases he : j = i
    · rw [he,d.regular_split.proj_same (d.regular_split.weight_proj _ _),sub_self]
    rw [d.regular_split.proj_other he (d.regular_split.weight_proj _ _),sub_zero]
    exact (le_or_gt (d.height j) (d.height i)).elim (h.2 j he) (k j)
  rw [hx]
  exact d.regular_split.weight_proj _ _

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem act_ne (G : AffineGroup K A) (g : G.Point K) {x : A} (hx : x ≠ 0) :
    G.regularL g x ≠ 0 := by
  intro hz
  have h := congrArg (G.regularL g⁻¹) hz
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at h
  exact hx h

theorem exists_highest (red : G.Reductive) (d : F.Data) :
    ∃ x : A, x ≠ 0 ∧ d.weights.Highest G.regularL d.rootSum x := by
  let q := d.orderSectionData red
  obtain ⟨rank,_⟩ := root_structure K G red F d
  let i : d.Λ := regularWeight rank.support.signed q.opposes
  exact ⟨_,q.topSection_ne i,q.topSection_high i⟩

theorem highest_plus (red : G.Reductive) {i : F.P} {x : A}
    (hx : d.weights.Highest G.regularL i x) {b : G.Point K} (hb : b ∈ F.plus) :
    G.regularL b x ∈ d.weights.eig G.regularL i := by
  rw [(d.halves red).1] at hb
  obtain ⟨t,ht,u,hu,rfl⟩ := F.T.half_mem.mp hb
  have hu' : u ∈ F.U := by rw [(d.radicals red).1]; exact hu
  rw [map_mul,mul_apply_eq_comp,hx.2 _ hu',(d.weights.mem_eig _).mp hx.1 _ ht]
  exact Submodule.smul_mem _ _ hx.1

theorem plus_lowest (red : G.Reductive) {i : F.P} {x : A}
    (hx : x ∈ d.weights.eig G.regularL i) (hne : x ≠ 0)
    {b : G.Point K} (hb : b ∈ F.plus) : LowestAt d (G.regularL b x) i := by
  let q := d.orderSectionData red
  rw [(d.halves red).1] at hb
  obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := F.T.half_mem.mp hb
  have hu' : u ∈ F.U := by rw [(d.radicals red).1]; exact hu
  have h (j : F.P) (hj : d.height j ≤ d.height i) :
      d.regular_split.proj j (G.regularL (F.T.τ t * u) x) =
        (character j t : K) • d.regular_split.proj j x := by
    have he := q.big.up u hu' i x hx j hj
    change d.regular_split.proj j (G.regularL u x - x) = 0 at he
    rw [map_sub,sub_eq_zero] at he
    rw [map_mul,mul_apply_eq_comp,d.regular_split.torus_proj (show F.T.τ t ∈ F.T.τ.range
      from ⟨t,rfl⟩),he]
    change F.T.χ j _ • _ = _
    rw [F.T.χ_apply]
  constructor
  · rw [h _ le_rfl,d.regular_split.proj_same hx]
    exact smul_ne_zero (character i t).ne_zero hne
  intro j hj hl
  rw [h _ hl,d.regular_split.proj_other hj hx,smul_zero]

theorem minus_bound (red : G.Reductive) {i : F.P} {x : A}
    (hx : x ∈ d.weights.eig G.regularL i) {b : G.Point K} (hb : b ∈ F.minus)
    (j : F.P) (hj : d.height i < d.height j) :
    d.regular_split.proj j (G.regularL b x) = 0 := by
  let q := d.orderSectionData red
  rw [(d.halves red).2] at hb
  obtain ⟨t,ht,u,hu,rfl⟩ := F.T.half_mem.mp hb
  have hu' : u ∈ F.Uminus := by rw [(d.radicals red).2]; exact hu
  have he := q.big.down u hu' i x hx j hj.le
  change d.regular_split.proj j (G.regularL u x - x) = 0 at he
  rw [map_sub,sub_eq_zero,d.regular_split.proj_other
    (show j ≠ i from fun e => hj.ne (congrArg d.height e.symm)) hx] at he
  rw [map_mul,mul_apply_eq_comp,d.regular_split.torus_proj ht,he,smul_zero]

theorem cell_lowest (red : G.Reductive) {x : A} (hx : x ≠ 0)
    (hh : d.weights.Highest G.regularL d.rootSum x)
    {b n c : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hb : b ∈ F.plus)
    (hn : F.Implements n w.toLinearMap) (hc : c ∈ F.plus) :
    LowestAt d (G.regularL (b * n * c) x) (w d.rootSum) := by
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
  exact plus_lowest red (hn.weight (highest_plus red hh hc))
    (act_ne G n (act_ne G c hx)) hb

theorem highest_detects_plus (red : G.Reductive) {x : A} (hx : x ≠ 0)
    (hh : d.weights.Highest G.regularL d.rootSum x) {g : G.Point K}
    (hg : G.regularL g x ∈ d.weights.eig G.regularL d.rootSum) : g ∈ F.plus := by
  obtain ⟨b,hb,n,w,hn,c,hc,rfl⟩ := bruhat red F d g
  have h := cell_lowest red hx hh hb hn hc
  have he : w d.rootSum = d.rootSum := by
    by_contra hne
    exact h.1 (d.regular_split.proj_other hne hg)
  have hw : w.toLinearMap = 1 := LinearMap.ext (sum_stabilizer red d hn he)
  rw [hw] at hn
  exact F.plus.mul_mem (F.plus.mul_mem hb (F.torus_plus (torus_of_id red d hn))) hc

end PhaseTwo.Rep
