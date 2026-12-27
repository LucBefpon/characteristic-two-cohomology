import CharTwo.VertexDirectTransition

/-!
# Evaluation at one and eventual equality

Every torsion cocycle comes from some quotient. Vanishing of its class
means precisely that it is a boundary after pullback to a later quotient.
This statement includes cohomological degree zero.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m k n : ℕ} {j : ℤ}

def evaluate (U : IndexedAlgebra K R ℤ) (m n : ℕ) (j : ℤ) :
    Z U m n j →ₗ[K] cycles U n j where
  toFun x := ⟨x.val 1,(mem_cycles U).mpr
    ⟨⟨((mem_Z _).mp x.property).1,m,killed x.val⟩,((mem_Z _).mp x.property).2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_previous {y : Maps U m n} (hy : y ∈ previous U m n j) :
    y 1 ∈ incoming U n j := by
  cases n with
  | zero =>
    rw [incoming_zero,Submodule.mem_bot]
    exact ((mem_previous _).mp hy).2 rfl
  | succ n =>
    rw [incoming_succ]
    exact ⟨((mem_previous _).mp hy).1,m,killed y⟩

theorem represent_previous {y : I K R n} (hy : y ∈ incoming U n j) (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ ∃ z ∈ previous U k n j, z 1 = y := by
  cases n with
  | zero =>
    rw [incoming_zero,Submodule.mem_bot] at hy
    exact ⟨m,le_rfl,0,Submodule.zero_mem _,hy.symm⟩
  | succ n =>
    rw [incoming_succ] at hy
    obtain ⟨hg,l,hl⟩ := hy
    have hk : ∀ a ∈ (irrelevant U)^(m+l), a • y = 0 :=
      fun a ha => hl a (Ideal.pow_le_pow_right (Nat.le_add_left l m) ha)
    refine ⟨m+l,Nat.le_add_right _ _,fromValue y hk,?_,fromValue_one y hk⟩
    rwa [previous_succ,mem_maps,fromValue_one]

/-- The canonical map from each Ext group into local cohomology. -/
def inclusion (U : IndexedAlgebra K R ℤ) (m n : ℕ) (j : ℤ) :
    Piece U m n j →ₗ[K] LocalCohomology U n j :=
  (B U m n j).liftQ ((cls U n j).comp (evaluate U m n j)) (by
    intro x hx
    obtain ⟨y,hy,he⟩ := (mem_B x).mp hx
    apply (cls_zero_iff U _).mpr
    exact ⟨y 1,eval_previous hy,LinearMap.congr_fun he 1⟩)

theorem inclusion_ofCycle (x : Z U m n j) :
    inclusion U m n j (ofCycle U m n j x) = cls U n j (evaluate U m n j x) := rfl

theorem compatible (h : m ≤ k) (x : Piece U m n j) :
    inclusion U k n j (transition U h n j x) = inclusion U m n j x := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rw [transition_ofCycle,inclusion_ofCycle,inclusion_ofCycle]
  exact congrArg (cls U _ _) (Subtype.ext (pull_cycle_one h z))

theorem represent_cycle (x : cycles U n j) : ∃ m, ∃ z : Z U m n j, evaluate U m n j z = x := by
  obtain ⟨⟨hg,m,hk⟩,hd⟩ := (mem_cycles U).mp x.property
  refine ⟨m,⟨fromValue x.val hk,(mem_Z _).mpr ?_⟩,Subtype.ext (fromValue_one x.val hk)⟩
  rw [fromValue_one]
  exact ⟨hg,hd⟩

theorem represent (x : LocalCohomology U n j) : ∃ m, ∃ z : Piece U m n j, inclusion U m n j z = x := by
  obtain ⟨z,rfl⟩ := cls_surjective U _ _ x
  obtain ⟨m,y,rfl⟩ := represent_cycle z
  exact ⟨m,ofCycle U m n j y,rfl⟩

theorem eventual_zero (x : Piece U m n j) :
    inclusion U m n j x = 0 ↔ ∃ k, ∃ h : m ≤ k, transition U h n j x = 0 := by
  constructor
  · obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
    rw [inclusion_ofCycle,cls_zero_iff]
    rintro ⟨y,hy,he⟩
    obtain ⟨k,h,w,hw,hw'⟩ := represent_previous hy m
    refine ⟨k,h,(ofCycle_zero _).mpr ⟨w,hw,maps_ext ?_⟩⟩
    rw [d_apply,hw',pull_cycle_one]
    exact he
  rintro ⟨k,h,he⟩
  rw [←compatible h,he,map_zero]

theorem eventual_eq (x : Piece U m n j) (y : Piece U k n j) :
    inclusion U m n j x = inclusion U k n j y ↔
      ∃ l, ∃ h : m ≤ l, ∃ e : k ≤ l, transition U h n j x = transition U e n j y := by
  constructor
  · intro he
    let h := Nat.le_add_right m k
    let e := Nat.le_add_left k m
    obtain ⟨l,b,hb⟩ := (eventual_zero (transition U h n j x - transition U e n j y)).mp
      (by rw [map_sub,compatible,compatible,he,sub_self])
    rw [map_sub,transition_comp,transition_comp,sub_eq_zero] at hb
    exact ⟨l,h.trans b,e.trans b,hb⟩
  rintro ⟨l,h,e,he⟩
  rw [←compatible h x,←compatible e y,he]

end
end CharTwo.Canonical.Direct
