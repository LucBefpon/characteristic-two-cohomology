import CharTwo.VertexDualComplex

/-!
# The connecting map for one parameter

Precomposing a coinduced vector with the division operator gives a
homogeneous preimage under multiplication by a parameter power. For
two such lifts, congruence modulo boundaries after multiplication
implies congruence of their differentials in the smaller complex.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Canonical Free Regular
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {S : Finset σ} {m n : ℕ} {i : σ} {j : ℤ}
    [Fintype σ] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (P : Presentation K (Degree U) d w r g) (G : Grading (algebraMap K R) (Degree U))

abbrev amount (d m : ℕ) : ℤ := (m : ℤ)*d

include P G in
theorem power_degree (i : σ) (m : ℕ) : r i ^ m ∈ U.space (amount d m) :=
  G.power (P.parameter i) m

def lift (i : σ) (m n : ℕ) : Term K R n →ₗ[K] Term K R n where
  toFun x := Bar.Coind.ofLin ((atArg K R n x).comp (P.strip i m))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem at_lift (i : σ) (m n : ℕ) (x : Term K R n) (a : R) :
    atArg K R n (lift P i m n x) a = atArg K R n x (P.strip i m a) := rfl

theorem smul_lift (i : σ) (m n : ℕ) (x : Term K R n) : r i^m • lift P i m n x = x := by
  apply Canonical.ext
  intro a
  rw [at_smul,at_lift,P.strip_power]

include G in
theorem lift_mem (hi : i ∉ S) {x : Term K R n} (hx : x ∈ stage U r S m n j)
    {p : ℤ} (he : j - amount d m = p) : lift P i m n x ∈ stage U r S m n p := by
  constructor
  · intro k a ha
    rw [at_lift]
    have h := (homogeneous_succ U).mp hx.1 _ _ (P.strip_degree G i m ha)
    rwa [show j+(k-(m : ℤ)*d) = p+k by unfold amount at he;omega] at h
  intro b hb
  apply Canonical.ext
  intro a
  have hn : i ≠ b := fun e => hi (e.symm ▸ hb)
  rw [at_smul,at_lift,P.strip_other hn,← at_smul,hx.2 b hb,at_zero]
  rfl

variable [DecidableEq σ] [CharP K 2]

include P G in
theorem lift_boundary (hi : i ∉ S) {x : Term K R n}
    (hx : x ∈ stage U r S m n j)
    (h : r i^m • x ∈ boundary U r S m n (amount d m+j)) :
    δ K R n x ∈ boundary U r (insert i S) m (n+1) j := by
  cases n with
  | zero =>
    rw [boundary_zero,Submodule.mem_bot] at h
    exact mem_boundary.mpr ⟨x,stage_insert.mpr ⟨hx,h⟩,rfl⟩
  | succ n =>
    obtain ⟨y,hy,he⟩ := mem_boundary.mp h
    let z := lift P i m n y
    have hz : z ∈ stage U r S m n j := lift_mem P G hi hy (by omega)
    refine mem_boundary.mpr ⟨x-δ K R n z,stage_insert.mpr
      ⟨Submodule.sub_mem _ hx (stage_d hz),?_⟩,?_⟩
    · rw [smul_sub,← map_smul,show r i^m • z = y from smul_lift P _ _ _ _,he,sub_self]
    rw [map_sub,square K R,sub_zero]

include P G in
theorem compare (hi : i ∉ S) {x y : Term K R n} (hx : x ∈ stage U r S m n j)
    (hy : y ∈ stage U r S m n j)
    (h : r i^m • x - r i^m • y ∈ boundary U r S m n (amount d m+j)) :
    δ K R n x - δ K R n y ∈ boundary U r (insert i S) m (n+1) j := by
  rw [← map_sub]
  exact lift_boundary P G hi ((stage U r S m n j).sub_mem hx hy) (by rw [smul_sub];exact h)

/-- Only the vanishing above the number of parameters is needed
to obtain the top group. -/
def Above (U : IndexedAlgebra K R ℤ) (r : σ → R) (S : Finset σ) (n : ℕ) : Prop :=
  ∀ {m k : ℕ} {j : ℤ} {x : Term K R k}, n < k →
    x ∈ closed U r S m k j → x ∈ boundary U r S m k j

omit [DecidableEq σ] [Fintype σ] in
theorem above_empty : Above U r ∅ 0 := by
  intro m k j x h hx
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨y,hy,he⟩ := homogeneous_exact U hx.1.1 (mem_closed.mp hx).2
    exact mem_boundary.mpr ⟨y,⟨hy,by simp⟩,he⟩

include P G in
theorem above_insert (hi : i ∉ S) (h : Above U r S n) : Above U r (insert i S) (n+1) := by
  intro m k j x hk hx
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨hs,ha⟩ := stage_insert.mp hx.1
    have hz := h (show n < k+1 by omega) (mem_closed.mpr ⟨hs,(mem_closed.mp hx).2⟩)
    obtain ⟨y,hy,he⟩ := mem_boundary.mp hz
    rw [← he]
    apply lift_boundary P G hi hy
    apply h (show n < k by omega)
    exact mem_closed.mpr ⟨stage_smul (power_degree P G _ _) hy rfl,
      by rw [map_smul,he,ha]⟩

end CharTwo.Vertex.Duality
