import CharTwo.VertexSplit

/-!
# Domains and the highest nonzero height

The first potentially nonzero product component of two filtered
elements is exactly the product of their two highest symbols. This
transfers the domain property to the filtered ring.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Split

set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    (A : Split K HC HR)

theorem top {x : C} (hx : x ≠ 0) :
    ∃ n, A.proj n x ≠ 0 ∧ ∀ i, n < i → A.proj i x = 0 := by
  classical
  obtain ⟨S,hS⟩ := A.decompose x
  let T := S.filter fun i => A.proj i x ≠ 0
  have ht : T.Nonempty := by
    by_contra h
    apply hx
    rw [← hS]
    exact Finset.sum_eq_zero fun i hi => by_contra fun hn => h ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  refine ⟨T.max' ht,(Finset.mem_filter.mp (T.max'_mem ht)).2,?_⟩
  intro i hi
  by_contra hn
  have hm : i ∈ T := Finset.mem_filter.mpr ⟨by_contra (fun h => hn (A.outside hS h)),hn⟩
  exact hi.not_ge (Finset.le_max' T i hm)

theorem product_top {x y : C} {n m : ℕ}
    (hx : A.proj n x ≠ 0) (ha : ∀ i, n < i → A.proj i x = 0)
    (hy : A.proj m y ≠ 0) (hb : ∀ i, m < i → A.proj i y = 0) :
    A.proj (n+m) (A.lift.symm (A.lift x * A.lift y)) = A.proj n x * A.proj m y := by
  obtain ⟨S,hS⟩ := A.decompose x
  obtain ⟨T,hT⟩ := A.decompose y
  have hs : n ∈ S := by_contra fun h => hx (A.outside hS h)
  have ht : m ∈ T := by_contra fun h => hy (A.outside hT h)
  have hterm (i j : ℕ) : A.proj (n+m)
      (A.lift.symm (A.lift (A.proj i x) * A.lift (A.proj j y))) =
      if i = n ∧ j = m then A.proj n x * A.proj m y else 0 := by
    by_cases hi : n < i
    · rw [ha i hi,map_zero,zero_mul,map_zero,map_zero,ite_eq_right (by omega)]
    by_cases hj : m < j
    · rw [hb j hj,map_zero,mul_zero,map_zero,map_zero,ite_eq_right (by omega)]
    rw [A.leading (A.pure i x) (A.pure j y) _ (by omega)]
    split
    · next he =>
        have hin : i = n := by omega
        have hjm : j = m := by omega
        rw [hin,hjm,ite_eq_left ⟨rfl,rfl⟩]
    rw [ite_eq_right (by omega)]
  have he : A.lift x = ∑ i ∈ S, A.lift (A.proj i x) := by rw [← map_sum,hS]
  have he' : A.lift y = ∑ j ∈ T, A.lift (A.proj j y) := by rw [← map_sum,hT]
  rw [he,he',Finset.sum_mul,map_sum,map_sum]
  simp only [Finset.mul_sum,map_sum,hterm,ite_and]
  rw [Finset.sum_eq_single_of_mem n hs]
  · simp [ht]
  intro i _ hi
  simp [hi]

include A in
theorem domain [IsDomain C] : IsDomain R := by
  have he : A.lift 1 ≠ 0 := fun h => one_ne_zero (A.lift.injective (h.trans (map_zero _).symm))
  let := nontrivial_of_ne _ _ he
  let : NoZeroDivisors R := by
    constructor
    intro x y h
    by_contra! hn
    obtain ⟨x,rfl⟩ := A.lift.surjective x
    obtain ⟨y,rfl⟩ := A.lift.surjective y
    obtain ⟨n,hx,ha⟩ := A.top (x := x) (fun h => hn.1 (by rw [h,map_zero]))
    obtain ⟨m,hy,hb⟩ := A.top (x := y) (fun h => hn.2 (by rw [h,map_zero]))
    have ht := A.product_top hx ha hy hb
    rw [h,map_zero,map_zero] at ht
    exact mul_ne_zero hx hy ht.symm
  exact NoZeroDivisors.to_isDomain R

end CharTwo.Vertex.Transfer.Split
