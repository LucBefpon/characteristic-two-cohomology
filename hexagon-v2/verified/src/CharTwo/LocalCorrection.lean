import CharTwo.LocalPages

/-!
# Correction of a homogeneous second-page cycle

Homogeneous components give the exact two-step cycle and boundary
conditions for the filtration by powers of the origin ideal.
-/
namespace CharTwo.Local.Split
noncomputable section
open MvPolynomial Frontier.Lift

variable {ι K : Type} [Field K] (P : Split ι K)

/-- The two parts of the translated field on the polynomial ring. -/
def orders : Orders (Q ι K) where
  F n := (origin ι K ^ n).toAddSubgroup
  H n := (homogeneousSubmodule ι K n).toAddSubgroup
  d₀ := P.d₀.toLinearMap.toAddMonoidHom
  d₁ := P.d₁.toLinearMap.toAddMonoidHom

theorem mem_F {n : ℕ} {x : Q ι K} : x ∈ P.orders.F n ↔ x ∈ origin ι K ^ n := Iff.rfl

theorem mem_H {n : ℕ} {x : Q ι K} : x ∈ P.orders.H n ↔ x.IsHomogeneous n :=
  mem_homogeneousSubmodule _ _

theorem stable {n : ℕ} {x : Q ι K} (hx : x ∈ origin ι K ^ n) : P.D.d x ∈ origin ι K ^ n := by
  apply mem_origin_pow_iff.mpr
  intro j hj
  rw [P.formula,map_add,← P.component₀,mem_origin_pow_iff.mp hx _ hj,map_zero,zero_add]
  cases j with
  | zero => exact P.component₁_zero x
  | succ j => rw [← P.component₁,mem_origin_pow_iff.mp hx _ (by omega),map_zero]

theorem good [Finite ι] [CharP K 2] : P.orders.Good where
  dec := fun _ _ h => Ideal.pow_le_pow_right h
  inside := fun _ _ h => homogeneous_origin (P.mem_H.mp h)
  unique := fun h => high_homogeneous (P.mem_H.mp h)
  symbol := fun {n} {x} h => ⟨homogeneousComponent n x,
    P.mem_H.mpr (component_hom _ _),remainder (P.mem_F.mp h)⟩
  first := fun _ _ h => P.mem_H.mpr (P.hom₀ (P.mem_H.mp h))
  second := fun _ _ h => P.mem_H.mpr (P.hom₁ (P.mem_H.mp h))
  stable := fun _ _ h => P.stable h
  square := P.square
  deep := by
    intro n
    obtain ⟨c,hc⟩ := deep P.D (origin ι K)
    exact ⟨n+c,fun x h => hc n x h⟩

theorem component_cycle {x : Q ι K} (hx : P.Closed x) (n : ℕ) :
    P.orders.Cycle n (homogeneousComponent n x) := by
  obtain ⟨h,y,he⟩ := hx
  refine ⟨P.mem_H.mpr (component_hom _ _),?_,homogeneousComponent (n+1) y,
    P.mem_H.mpr (component_hom _ _),?_⟩
  · change P.d₀ _ = 0
    rw [P.component₀,h,map_zero]
  change P.d₁ _ = P.d₀ _
  rw [P.component₁,P.component₀,he]

theorem closed_of_cycle {n : ℕ} {x : Q ι K} (h : P.orders.Cycle n x) : P.Closed x :=
  ⟨h.2.1,h.2.2.choose,h.2.2.choose_spec.2⟩

theorem cycle_of_homogeneous {n : ℕ} {x : Q ι K} (h : P.Closed x)
    (hh : x.IsHomogeneous n) : P.orders.Cycle n x := by
  have := P.component_cycle h n
  rwa [hom_component_self hh] at this

theorem closed_component {x : Q ι K} (h : P.Closed x) (n : ℕ) :
    P.Closed (homogeneousComponent n x) :=
  P.closed_of_cycle (P.component_cycle h n)

variable [CharP K 2]

/-- Passing to components of an early boundary keeps both witnesses
in the required degrees, including the case of degree zero. -/
theorem early_component {x : Q ι K} (hx : P.Closed x) (hz : P.label x hx = 0)
    (n : ℕ) : P.orders.Early n (homogeneousComponent n x) := by
  obtain ⟨c,e,he,eq⟩ := (P.label_zero_iff hx).mp hz
  refine ⟨homogeneousComponent n c,P.mem_H.mpr (component_hom _ _),?_⟩
  cases n with
  | zero =>
    refine ⟨0,(P.orders.H _).zero_mem,fun _ => rfl,map_zero _,?_⟩
    change homogeneousComponent 0 x = P.d₀ _ + P.d₁ 0
    rw [eq,map_add,P.component₁_zero,P.component₀,map_zero]
  | succ n =>
    refine ⟨homogeneousComponent n e,P.mem_H.mpr (component_hom _ _),by omega,?_,?_⟩
    · change P.d₀ _ = 0
      rw [P.component₀,he,map_zero]
    change homogeneousComponent (n+1) x = P.d₀ _ + P.d₁ _
    rw [eq,map_add,P.component₀,P.component₁]

theorem label_zero_early {n : ℕ} {x : Q ι K} (hx : P.Closed x) (hh : x.IsHomogeneous n) :
    P.label x hx = 0 ↔ P.orders.Early n x := by
  constructor
  · intro hz
    have he := P.early_component hx hz n
    rwa [hom_component_self hh] at he
  rintro ⟨c,_,e,_,_,he,eq⟩
  exact (P.label_zero_iff hx).mpr ⟨c,e,he,eq⟩

/-- Once every incoming class is early the homogeneous representative
can be lifted to an actual cycle with the specified leading term. -/
theorem corrected [Finite ι] (h : ∀ n x, P.orders.Hit n x → P.orders.Early n x)
    {n : ℕ} {x : Q ι K} (hx : P.Closed x) (hh : x.IsHomogeneous n) :
    ∃ t ∈ origin ι K ^ (n+1), P.D.d (x+t) = 0 :=
  (Orders.actual_of_cycle P.good h (P.cycle_of_homogeneous hx hh)).2

end
end CharTwo.Local.Split
