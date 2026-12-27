import PhaseTwo.RepLevi

/-!
# Choosing the inherited chamber

A small perturbation of an integral regular cocharacter, followed by
a common rescaling, separates every weight in a prescribed finite set.
It preserves all strict inequalities on that set. This lets us apply
the half-subgroup construction of opposite Borels while keeping the
chamber induced from the ambient reductive group.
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

open CharTwo.Symbol

theorem refine_order {r : ℕ} (η : CharTwo.Lattice r) (S : Finset (CharTwo.Lattice r)) :
    ∃ θ : CharTwo.Lattice r, Set.InjOn (fun i => Lattice.pair i θ) (S : Set _) ∧
      ∀ i ∈ S, ∀ j ∈ S, Lattice.pair i η < Lattice.pair j η →
        Lattice.pair i θ < Lattice.pair j θ := by
  obtain ⟨ν,hν⟩ := Lattice.separates S
  let M := ∑ i ∈ S, |Lattice.pair i ν|
  let k : ℤ := 2 * M + 1
  have hb (i) (hi : i ∈ S) : |Lattice.pair i ν| ≤ M :=
    Finset.single_le_sum (f := fun i => |Lattice.pair i ν|) (fun _ _ => abs_nonneg _) hi
  let θ := k • η + ν
  have hθ (i : CharTwo.Lattice r) :
      Lattice.pair i θ = k * Lattice.pair i η + Lattice.pair i ν := by
    unfold θ
    rw [pair_add]
    simp only [Lattice.pair,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Finset.mul_sum,mul_left_comm]
  have hlt (i) (hi : i ∈ S) (j) (hj : j ∈ S)
      (he : Lattice.pair i η < Lattice.pair j η) : Lattice.pair i θ < Lattice.pair j θ := by
    have hi' := abs_le.mp (hb i hi)
    have hj' := abs_le.mp (hb j hj)
    have hk : 0 ≤ k := by unfold k; omega
    have h := mul_le_mul_of_nonneg_left (show Lattice.pair i η + 1 ≤ Lattice.pair j η by omega) hk
    rw [mul_add,mul_one] at h
    rw [hθ,hθ]
    unfold k at *
    omega
  refine ⟨θ,?_,hlt⟩
  intro i hi j hj h
  rcases lt_trichotomy (Lattice.pair i η) (Lattice.pair j η) with he|he|he
  · exact ((hlt _ hi _ hj he).ne h).elim
  · apply hν hi hj
    change Lattice.pair i θ = Lattice.pair j θ at h
    rwa [hθ,hθ,he,add_right_inj] at h
  exact ((hlt _ hj _ hi he).ne h.symm).elim

theorem ordered_line {r : ℕ} (T : G.Torus r) {η : CharTwo.Lattice r}
    (hr : T.RegularLine η) {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {ρ : Action K (G.Point K) V} (s : T.testWeights.Split ρ) :
    ∃ θ, T.RegularLine θ ∧ T.Orders s θ ∧
      ∀ i, i ≠ 0 → ∀ v : G.lie, v ≠ 0 → T.Weight i v →
        0 < Lattice.pair i θ → 0 < Lattice.pair i η := by
  classical
  let := G.finite_lie
  obtain ⟨S,hS⟩ := T.indices_finite T.local_split
  obtain ⟨R,hR⟩ := T.indices_finite s
  let U := insert 0 (S ∪ R)
  obtain ⟨θ,hi,hl⟩ := refine_order η U
  have h₀ : 0 ∈ U := Finset.mem_insert_self _ _
  have had (i) (v : G.lie) (hv : v ≠ 0) (hw : T.Weight i v) : i ∈ U := by
    have hm : i ∈ S := hS i v (by rw [T.local_split.proj_same (T.test_eig_iff.mpr hw)]; exact hv)
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hm)
  refine ⟨θ,fun i hn v hv hw h => hn (hi (had i v hv hw) h₀ (h.trans (zero_pair θ).symm)),
    fun i j x y hx hy h => ?_,fun i hn v hv hw hp => ?_⟩
  · exact hi (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hR i x hx)))
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hR j y hy))) h
  have hne := hr i hn v hv hw
  by_contra! h
  have hlt := hl _ (had i v hv hw) _ h₀ (by rw [zero_pair]; omega)
  rw [zero_pair] at hlt
  omega

theorem inherited_chamber {r : ℕ} (red : G.Reductive) (T : G.Torus r) (ht : T.Maximal)
    {η : CharTwo.Lattice r} (hr : T.RegularLine η) :
    ∃ B C, G.Borel B ∧ G.Borel C ∧ B ⊓ C = T.τ.range ∧
      ∀ i, i ≠ 0 → ∀ v ∈ subgroupLie B, v ≠ 0 → T.Weight i v → 0 < Lattice.pair i η := by
  let := red.domain
  obtain ⟨W,_,_,ρ,D,hD⟩ := G.lineOrbit_exists
  let := hD.finite
  let s := T.split_regular hD.regular
  obtain ⟨θ,hθ,ho,hs⟩ := ordered_line T hr s
  have hc := T.structureCriteria red ht
  exact ⟨_,_,T.half_borel s hc red hθ ho hD,
    T.half_borel s hc red (T.reverse_regular hθ) (T.reverse_orders s ho) hD,
    T.half_intersection θ,fun i hi v hv hn hw =>
      hs i hi v hn hw (half_weight_pos T hi hv hn hw)⟩

end PhaseTwo.Rep
