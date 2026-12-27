import CharTwo.LocalTorusSolvable

/-!
# A dense product for a regular cocharacter

The zero weight is toral. Every nonzero adjoint weight has an
equivariant polynomial path, and the sign of its cocharacter
pairing puts that path in one of the two contracted subgroups.
The ordered product thus admits every tangent direction.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice Symbol Polynomial Point
open scoped Pointwise
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
    {π : Action K (G.Point K) V} {η a : Lattice r} {v : G.lie}

def RegularLine (η : Lattice r) : Prop :=
  ∀ i : Lattice r, i ≠ 0 → ∀ v : G.lie, v ≠ 0 → T.Weight i v → Lattice.pair i η ≠ 0

theorem reverse_regular (h : T.RegularLine η) : T.RegularLine (-η) := by
  intro i hi x hx hw
  rw [reverse_pair]
  exact neg_ne_zero.mpr (h _ hi _ hx hw)

variable [Infinite K]

theorem reverse_orders (s : T.testWeights.Split π) (ho : T.Orders s η) :
    T.Orders s (-η) := by
  intro i j x y hx hy he
  rw [reverse_pair,reverse_pair,neg_inj] at he
  exact ho _ _ _ _ hx hy he

variable [CharP K 2] [Algebra.FiniteType K A]

theorem local_split : T.testWeights.Split G.localAction := by
  classical
  intro x
  obtain ⟨S,w,hw,he⟩ := T.ad_expansion x
  refine ⟨S,fun i => if i ∈ S then w i else 0,fun i => ?_,fun i hi => ite_eq_right hi,?_⟩
  · dsimp only
    split
    · next hi => exact T.test_eig_iff.mpr (hw i hi).1
    · exact Submodule.zero_mem _
  exact (Finset.sum_congr rfl (fun i hi => ite_eq_left hi)).trans he

theorem regular_line_exists (s : T.testWeights.Split π) [Module.Finite K V] :
    ∃ η : Lattice r, T.RegularLine η ∧ T.Orders s η := by
  classical
  let := G.finite_lie
  obtain ⟨S,hS⟩ := T.indices_finite T.local_split
  obtain ⟨R,hR⟩ := T.indices_finite s
  obtain ⟨η,hη⟩ := Lattice.separates (insert 0 (S ∪ R))
  refine ⟨η,fun i hi v hv hw h => hi ?_,fun i j x y hx hy h => ?_⟩
  · have hm : i ∈ S := hS i v (by rw [T.local_split.proj_same (T.test_eig_iff.mpr hw)];exact hv)
    exact hη (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm)) (Finset.mem_insert_self _ _)
      (h.trans (zero_pair η).symm)
  · exact hη (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hR i x hx)))
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hR j y hy))) h

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem WeightPath.velocity {T : G.Torus r} (p : T.WeightPath a v) :
    HasVelocity (fun t => specializeAt t p.path) v := by
  intro b
  have he := RationalPath.First.polynomial (p.path.eval b)
  rw [coeff_zero_eq_eval_zero,← specializeAt_eval,p.scaled.center,Point.one_eval,
    Algebra.algebraMap_self_apply,p.coeff] at he
  exact he

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem WeightPath.rising {T : G.Torus r} (p : T.WeightPath a v)
    (h : 0 < Lattice.pair a η) (x : K) : specializeAt x p.path ∈ T.rising η := by
  intro b
  refine ⟨(p.path.eval b).comp (X^(Lattice.pair a η).toNat * C x),?_,fun z => ?_⟩
  · rw [eval_comp,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul,← specializeAt_eval,
      p.scaled.center,Point.one_eval,Algebra.algebraMap_self_apply]
  · rw [eval_comp,eval_mul,eval_pow,eval_X,eval_C,← specializeAt_eval,T.flow_eq,
      p.scaled.scaling,character_pair,← Units.val_pow_eq_pow_val,← zpow_natCast,
      Int.toNat_of_nonneg h.le]

def cell (η : Lattice r) : Set (G.Point K) :=
  (T.half η : Set (G.Point K)) * (T.half (-η) : Set (G.Point K))

def cellDirections (η : Lattice r) : AddSubmonoid G.lie where
  carrier := {v | ∃ x y : G.lie, Along (T.half η : Set (G.Point K)) x ∧
    Along (T.half (-η) : Set (G.Point K)) y ∧ x+y = v}
  zero_mem' := ⟨0,0,Along.zero (T.half η).one_mem,Along.zero (T.half (-η)).one_mem,add_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,y,hx,hy,rfl⟩ ⟨z,w,hz,hw,rfl⟩
    exact ⟨_,_,hx.add hz (fun _ hu _ hv => (T.half η).mul_mem hu hv),
      hy.add hw (fun _ hu _ hv => (T.half (-η)).mul_mem hu hv),add_add_add_comm _ _ _ _⟩

variable [IsAlgClosed K]

omit [Infinite K] in
theorem weight_cell (hs : T.SelfCentralizing) (hr : T.RegularLine η)
    (red : G.Reductive) (hw : T.Weight a v) (hn : v ≠ 0) : v ∈ T.cellDirections η := by
  by_cases ha : a = 0
  · subst a
    exact ⟨v,0,⟨_,T.line_velocity (hs _ hw),fun _ => T.torus_half _ ⟨_,rfl⟩⟩,
      Along.zero (T.half (-η)).one_mem,add_zero _⟩
  let p := T.weightPath red ha hw
  rcases lt_or_gt_of_ne (hr _ ha _ hn hw) with h|h
  · have h' : 0 < Lattice.pair a (-η) := by rw [reverse_pair];omega
    exact ⟨0,v,Along.zero (T.half η).one_mem,
      ⟨_,p.velocity,fun t => T.rising_half _ (p.rising h' t)⟩,zero_add _⟩
  exact ⟨v,0,⟨_,p.velocity,fun t => T.rising_half _ (p.rising h t)⟩,
    Along.zero (T.half (-η)).one_mem,add_zero _⟩

omit [Infinite K] in
theorem cell_directions (hs : T.SelfCentralizing) (hr : T.RegularLine η)
    (red : G.Reductive) : G.AllDirections (T.cell η) := by
  intro x
  obtain ⟨S,w,hw,he⟩ := T.ad_expansion x
  have hm : x ∈ T.cellDirections η := by
    rw [← he]
    exact (T.cellDirections η).sum_mem fun i hi => T.weight_cell hs hr red (hw i hi).1 (hw i hi).2
  obtain ⟨y,z,hy,hz,rfl⟩ := hm
  exact hy.mul hz

omit [Infinite K] [CharP K 2] in
theorem cell_parametrized (η : Lattice r) : Parametrized (T.cell η) :=
  (T.half_closed η).parametrized.mul (T.half_closed (-η)).parametrized

end
end CharTwo.AffineGroup.Torus
