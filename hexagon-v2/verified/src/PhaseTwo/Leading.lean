import Extension.TangentAndRees

/-!
# Detecting the first degree of a filtered error

For a map on self-Ext with positive degree shift, the leading part of an
approximate Leibniz rule is a derivation. All projections concern the
original nonnegative cohomological grading. This argument requires no
separability or finite-dimensionality of the whole algebra.
-/

namespace PhaseTwo
open CharTwo CharTwo.AffineGroup CharTwo.Extension.ConstantRees
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

section Grading

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  (gr : NatGrading K R) (f : R →ₗ[K] R) (m : ℕ)

/-- The component of a linear map increasing degree by exactly `m`. -/
def componentValue (x : R) : R :=
  ∑ q ∈ (gr.decompose x).choose, gr.proj (q + m) (f (gr.proj q x))

theorem componentValue_sum (x : R) {S : Finset ℕ}
    (hs : (gr.decompose x).choose ⊆ S) :
    componentValue gr f m x = ∑ q ∈ S, gr.proj (q + m) (f (gr.proj q x)) := by
  apply Finset.sum_subset hs
  intro q _ hq
  rw [gr.proj_eq_zero_of_notMem (gr.decompose x).choose_spec hq, map_zero, map_zero]

def component (gr : NatGrading K R) (f : R →ₗ[K] R) (m : ℕ) : R →ₗ[K] R where
  toFun := componentValue gr f m
  map_add' x y := by
    let S := (gr.decompose (x + y)).choose ∪
      ((gr.decompose x).choose ∪ (gr.decompose y).choose)
    rw [componentValue_sum gr f m (x + y) (S := S) (by exact Finset.subset_union_left),
      componentValue_sum gr f m x (S := S)
        (Finset.subset_union_left.trans Finset.subset_union_right),
      componentValue_sum gr f m y (S := S)
        (Finset.subset_union_right.trans Finset.subset_union_right)]
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    let S := (gr.decompose (c • x)).choose ∪ (gr.decompose x).choose
    rw [componentValue_sum gr f m (c • x) (S := S) Finset.subset_union_left,
      componentValue_sum gr f m x (S := S) Finset.subset_union_right]
    simp only [RingHom.id_apply, map_smul, Finset.smul_sum]

theorem component_on {q : ℕ} {x : R} (hx : gr.proj q x = x) :
    component gr f m x = gr.proj (q + m) (f x) := by
  change componentValue gr f m x = _
  rw [componentValue_sum gr f m x (S := insert q (gr.decompose x).choose)
    (Finset.subset_insert _ _), Finset.sum_eq_single_of_mem q (Finset.mem_insert_self _ _), hx]
  intro r _ hr
  have hrx : gr.proj r x = 0 := by
    conv_lhs => rw [← hx]
    rw [gr.proj_idem, ite_eq_right hr]
  rw [hrx, map_zero, map_zero]

theorem proj_mul_hom {p q : ℕ} {x : R} (hx : gr.proj p x = x) (y : R) :
    gr.proj (p + q) (x * y) = x * gr.proj q y := by
  obtain ⟨S, hs⟩ := gr.decompose y
  rw [← hs, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← hx]
  rw [gr.proj_mul, gr.proj_idem, hx]
  by_cases h : q = j <;> simp [h]

theorem graded_leibniz (D : R →ₗ[K] R)
    (h : ∀ i x j y, D (gr.proj i x * gr.proj j y) =
      D (gr.proj i x) * gr.proj j y + gr.proj i x * D (gr.proj j y)) (x y : R) :
    D (x * y) = D x * y + x * D y := by
  obtain ⟨S, hS⟩ := gr.decompose x
  obtain ⟨T, hT⟩ := gr.decompose y
  rw [← hS, ← hT]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, h, Finset.sum_add_distrib]

end Grading

section Cohomology

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem proj_of_degree {x : G.FirstExt} {q : ℕ} (hx : x ∈ G.FirstExtq q) :
    (firstExtNatGrading G).proj q x = x := by
  have h : x ∈ G.extGrading.space (q : ℤ) := by
    change x ∈ G.extDegree (q : ℤ)
    rwa [G.extDegree_nat]
  change G.extInternal.proj (q : ℤ) x = x
  rw [G.extInternal.on_pure h, ite_eq_left rfl]

theorem degree_mul {x y : G.FirstExt} {p q : ℕ}
    (hx : x ∈ G.FirstExtq p) (hy : y ∈ G.FirstExtq q) :
    x * y ∈ G.FirstExtq (p + q) := by
  rw [← G.extDegree_nat, Nat.cast_add]
  exact G.extDegree_mul (by rwa [G.extDegree_nat]) (by rwa [G.extDegree_nat])

theorem degree_action (s : G.Smooth) {x : G.FirstExt} {q : ℕ}
    (hx : x ∈ G.FirstExtq q) (u : G.Dual) :
    G.extAction.rep.action u x ∈ G.FirstExtq q := by
  rw [← G.extDegree_nat]
  exact G.ext_part_stable s (q : ℤ) u ⟨x, by
    change x ∈ G.extDegree (q : ℤ)
    rwa [G.extDegree_nat]⟩

theorem proj_action (s : G.Smooth) (q : ℕ) (u : G.Dual) (x : G.FirstExt) :
    (firstExtNatGrading G).proj q (G.extAction.rep.action u x) =
      G.extAction.rep.action u ((firstExtNatGrading G).proj q x) := by
  let gr := firstExtNatGrading G
  obtain ⟨S, hs⟩ := gr.decompose x
  rw [← hs, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmem : gr.proj j x ∈ G.FirstExtq j := extInternal_proj_mem_FirstExtq j x
  have ha := proj_of_degree (degree_action s hmem u)
  change gr.proj q (G.extAction.rep.action u (gr.proj j x)) =
    G.extAction.rep.action u (gr.proj q (gr.proj j x))
  conv_lhs => rw [← ha]
  rw [show firstExtNatGrading G = gr from rfl, gr.proj_idem, gr.proj_idem, ha]
  split <;> simp

/-- The infinitesimal rigidity assertion needed for descent. -/
def NoRaising (G : AffineGroup K A) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ D : G.FirstExt →ₗ[K] G.FirstExt,
    (∀ x y, D (x * y) = D x * y + x * D y) →
    (∀ (u : G.Dual) x, G.extAction.rep.action u (D x) = D (G.extAction.rep.action u x)) →
    (∀ (q : ℕ) (x : G.FirstExt), x ∈ G.FirstExtq q → D x ∈ G.FirstExtq (q + m)) →
    ∀ x, D x = 0

theorem homogeneous_test {P : G.FirstExt → Prop}
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hpure : ∀ q, ∀ x ∈ G.FirstExtq q, P x) (x : G.FirstExt) : P x := by
  obtain ⟨S, hs⟩ := (firstExtNatGrading G).decompose x
  conv => arg 1; rw [← hs]
  exact Finset.sum_induction _ _ hadd (hpure 0 0 (Submodule.zero_mem _))
    (fun q _ => hpure q _ (extInternal_proj_mem_FirstExtq q x))

theorem component_equivariant (s : G.Smooth) (f : G.FirstExt →ₗ[K] G.FirstExt)
    (hf : ∀ (u : G.Dual) x, G.extAction.rep.action u (f x) = f (G.extAction.rep.action u x))
    (m : ℕ) (u : G.Dual) (x : G.FirstExt) :
    G.extAction.rep.action u (component (firstExtNatGrading G) f m x) =
      component (firstExtNatGrading G) f m (G.extAction.rep.action u x) := by
  induction x using homogeneous_test with
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hpure q x hx =>
    rw [component_on _ _ _ (proj_of_degree hx),
      component_on _ _ _ (proj_of_degree (degree_action s hx u)), ← proj_action s, hf]

theorem leibniz_of_pure (D : G.FirstExt →ₗ[K] G.FirstExt)
    (h : ∀ p, ∀ x ∈ G.FirstExtq p, ∀ q, ∀ y ∈ G.FirstExtq q,
      D (x * y) = D x * y + x * D y) (x y : G.FirstExt) :
    D (x * y) = D x * y + x * D y := by
  exact graded_leibniz (firstExtNatGrading G) D (fun i a j b =>
    h i _ (extInternal_proj_mem_FirstExtq i a) j _ (extInternal_proj_mem_FirstExtq j b)) x y

theorem component_leibniz (f : G.FirstExt →ₗ[K] G.FirstExt) (m : ℕ)
    (h : ∀ p, ∀ x ∈ G.FirstExtq p, ∀ q, ∀ y ∈ G.FirstExtq q,
      f (x * y) - (f x * y + x * f y) ∈ extTail G (p + q + m + 1)) :
    ∀ x y, component (firstExtNatGrading G) f m (x * y) =
      component (firstExtNatGrading G) f m x * y + x * component (firstExtNatGrading G) f m y := by
  apply leibniz_of_pure
  intro p x hx q y hy
  let gr := firstExtNatGrading G
  have hzero : gr.proj (p + q + m) (f (x * y) - (f x * y + x * f y)) = 0 :=
    h p x hx q y hy _ (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero, map_add] at hzero
  rw [component_on _ _ _ (proj_of_degree (degree_mul hx hy)),
    component_on _ _ _ (proj_of_degree hx), component_on _ _ _ (proj_of_degree hy)]
  change gr.proj (p + q + m) (f (x * y)) =
    gr.proj (p + m) (f x) * y + x * gr.proj (q + m) (f y)
  rw [hzero]
  congr 1
  · rw [show p + q + m = q + (p + m) by omega, mul_comm (f x),
      proj_mul_hom gr (proj_of_degree hy), mul_comm y]
  · rw [Nat.add_assoc, proj_mul_hom gr (proj_of_degree hx)]

def Raises (f : G.FirstExt →ₗ[K] G.FirstExt) (m : ℕ) : Prop :=
  ∀ q, ∀ x ∈ G.FirstExtq q, f x ∈ extTail G (q + m)

/-- Under infinitesimal rigidity an approximate derivation at every successive
order vanishes. This uses the separated grading, without a completion. -/
theorem zero_of_approximate (s : G.Smooth) (rigid : NoRaising G)
    (f : G.FirstExt →ₗ[K] G.FirstExt)
    (hf : ∀ (u : G.Dual) x, G.extAction.rep.action u (f x) = f (G.extAction.rep.action u x))
    (hstart : Raises f 1)
    (hstep : ∀ m, 0 < m → Raises f m →
      ∀ p, ∀ x ∈ G.FirstExtq p, ∀ q, ∀ y ∈ G.FirstExtq q,
        f (x * y) - (f x * y + x * f y) ∈ extTail G (p + q + m + 1)) :
    ∀ x, f x = 0 := by
  have rise : ∀ n, Raises f (n + 1) := by
    intro n
    induction n with
    | zero => exact hstart
    | succ n ih =>
      let D := component (firstExtNatGrading G) f (n + 1)
      have hD : ∀ x, D x = 0 := by
        apply rigid (n + 1) (Nat.succ_pos n) D (component_leibniz f _ (hstep _ (Nat.succ_pos n) ih))
          (component_equivariant s f hf _)
        intro q x hx
        unfold D
        rw [component_on _ _ _ (proj_of_degree hx)]
        exact extInternal_proj_mem_FirstExtq _ _
      intro q x hx j hj
      by_cases he : j = q + (n + 1)
      · subst j
        have hzero := hD x
        unfold D at hzero
        rw [component_on _ _ _ (proj_of_degree hx)] at hzero
        exact hzero
      exact ih q x hx j (by omega)
  intro x
  induction x using homogeneous_test with
  | hadd a b ha hb => rw [map_add, ha, hb, add_zero]
  | hpure q x hx =>
    obtain ⟨S, hs⟩ := extInternal_decompose_nat (f x)
    rw [← hs]
    exact Finset.sum_eq_zero fun j _ => rise j q x hx j (by omega)

end Cohomology

end
end PhaseTwo
