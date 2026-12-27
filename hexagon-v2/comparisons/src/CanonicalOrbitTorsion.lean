import CharTwo.VertexDualStage
import CharTwo.VertexDirectProjection
import CharTwo.VertexWeightedSystem
import CharTwo.Intersection

/-!
# Division in the union of parameter-power torsion complexes

Over a Noetherian domain the coinduced terms with support in an arbitrary
subset of the parameters are divisible by every nonzero homogeneous element.
The torsion bound may increase. A fixed bound would require an additional
regularity argument which is unavailable for a general normalization.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality
set_option autoImplicit false

variable {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {r : σ → R} {S : Finset σ}
    {n m d : ℕ} {j k q : ℤ} {x : Term K R n} {a : R}

def terms (U : IndexedAlgebra K R ℤ) (r : σ → R) (S : Finset σ)
    (n : ℕ) (j : ℤ) : Submodule K (Term K R n) where
  carrier := {z | ∃ m, z ∈ stage U r S m n j}
  zero_mem' := ⟨0,Submodule.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨m,h⟩ ⟨l,h'⟩
    exact ⟨m+l,Submodule.add_mem _ (stage_mono (Nat.le_add_right _ _) h)
      (stage_mono (Nat.le_add_left _ _) h')⟩
  smul_mem' := by
    rintro c z ⟨m,h⟩
    exact ⟨m,Submodule.smul_mem _ c h⟩

def bounds (U : IndexedAlgebra K R ℤ) (r : σ → R) (S : Finset σ)
    (n : ℕ) (j : ℤ) : Submodule K (Term K R n) where
  carrier := {z | ∃ m, z ∈ boundary U r S m n j}
  zero_mem' := ⟨0,Submodule.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨m,h⟩ ⟨l,h'⟩
    exact ⟨m+l,Submodule.add_mem _ (boundary_mono (Nat.le_add_right _ _) h)
      (boundary_mono (Nat.le_add_left _ _) h')⟩
  smul_mem' := by
    rintro c z ⟨m,h⟩
    exact ⟨m,Submodule.smul_mem _ c h⟩

theorem bounds_zero : bounds U r S 0 j = ⊥ := by
  apply le_bot_iff.mp
  rintro z ⟨m,h⟩
  exact h

theorem mem_bounds {z : Term K R (n+1)} :
    z ∈ bounds U r S (n+1) j ↔ ∃ t ∈ terms U r S n j, δ K R n t = z := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨t,ht,he⟩ := mem_boundary.mp h
    exact ⟨t,⟨m,ht⟩,he⟩
  rintro ⟨t,⟨m,h⟩,he⟩
  exact ⟨m,mem_boundary.mpr ⟨t,h,he⟩⟩

theorem terms_smul (ha : a ∈ U.space k) (hx : x ∈ terms U r S n j)
    (he : k+j = q) : a • x ∈ terms U r S n q := by
  obtain ⟨m,h⟩ := hx
  exact ⟨m,stage_smul ha h he⟩

theorem bounds_smul (ha : a ∈ U.space k) (hx : x ∈ bounds U r S n j)
    (he : k+j = q) : a • x ∈ bounds U r S n q := by
  obtain ⟨m,h⟩ := hx
  exact ⟨m,boundary_smul ha h he⟩

theorem terms_d (hx : x ∈ terms U r S n j) : δ K R n x ∈ terms U r S (n+1) j := by
  obtain ⟨m,h⟩ := hx
  exact ⟨m,stage_d h⟩

theorem terms_insert [DecidableEq σ] {i : σ} :
    x ∈ terms U r (insert i S) n j ↔ x ∈ terms U r S n j ∧ ∃ m : ℕ, r i^m • x = 0 := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨hx,he⟩ := stage_insert.mp h
    exact ⟨⟨m,hx⟩,m,he⟩
  rintro ⟨⟨m,h⟩,l,he⟩
  refine ⟨m+l,stage_insert.mpr ⟨stage_mono (Nat.le_add_right _ _) h,?_⟩⟩
  rw [pow_add,mul_smul,he,smul_zero]

theorem annihilate (hx : x ∈ stage U r S m n j) {b : R}
    (hb : b ∈ powerIdeal r S m) : b • x = 0 := by
  change b ∈ Submodule.span R ((fun i => r i ^ m) '' (S : Set σ)) at hb
  induction hb using Submodule.span_induction with
  | mem b h =>
    obtain ⟨i,hi,rfl⟩ := h
    exact hx.2 i hi
  | zero => exact zero_smul R _
  | add b c _ _ h h' => rw [add_smul,h,h',add_zero]
  | smul c b _ h => rw [smul_eq_mul,mul_smul,h,smul_zero]

theorem support_iff [Fintype σ] [IsNoetherianRing R] (L : Internal U)
    (hs : Free.System K (Degree U) d r) :
    x ∈ terms U r Finset.univ n j ↔ x ∈ supported U n j := by
  constructor
  · rintro ⟨m,h⟩
    let := hs.finite_residue
    have hp : generated r Finset.univ ≤ (powerIdeal r Finset.univ m).radical := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨m,generator_mem (fun i => r i^m) hi⟩
    have hle : irrelevant U ≤ (powerIdeal r Finset.univ m).radical := by
      apply Ideal.span_le.mpr
      rintro b ⟨i,hi,hb⟩
      exact ((Ideal.radical_mono hp).trans (Ideal.radical_idem _).le)
        (L.positive_radical hs.degree hb hi)
    obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
      (Ideal.fg_of_isNoetherianRing _)
    exact ⟨h.1,k,fun _ ha => annihilate h (hk ha)⟩
  intro h
  obtain ⟨m,hm⟩ := h.2
  refine ⟨m,h.1,fun i _ => hm _ (Ideal.pow_mem_pow ?_ _)⟩
  exact Ideal.subset_span (s := {a | ∃ j : ℤ, 0 < j ∧ a ∈ U.space j})
    ⟨d,by exact_mod_cast hs.pos,hs.degree i⟩

variable [IsNoetherianRing R] [IsDomain R]

/-- Artin–Rees ensures that a functional on multiples of a nonzero
element can be extended while retaining torsion support. -/
theorem divide_supported (L : Internal U) (hr : ∀ i, r i ∈ U.space d)
    (ha : a ∈ U.space k) (ha0 : a ≠ 0) (hx : x ∈ terms U r S n (k+j)) :
    ∃ y ∈ terms U r S n j, a • y = x := by
  obtain ⟨m,hm⟩ := hx
  let J := powerIdeal r S m
  obtain ⟨l,hl⟩ := artin_rees_ideals J (Ideal.span {a})
  let Q := (Ideal.Quotient.mkₐ K (J^(l+1))).toLinearMap
  let u := Q.comp (LinearMap.mulRight K a)
  have hk : u.ker ≤ (atArg K R n x).ker := by
    intro b hb
    have ht : b*a ∈ J^(l+1) := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hb)
    have h := hl (l+1) (show b*a ∈ J^(l+1) ⊓ Ideal.span {a} from
      ⟨ht,Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)⟩)
    rw [Nat.add_sub_cancel_left,pow_one,Ideal.mem_mul_span_singleton] at h
    obtain ⟨z,hz,he⟩ := h
    have hb' : b ∈ J := (mul_right_cancel₀ ha0 he) ▸ hz
    have h0 := congrArg (fun t => atArg K R n t 1) (annihilate hm hb')
    change atArg K R n (b • x) 1 = atArg K R n 0 1 at h0
    rw [at_smul,one_mul,at_zero] at h0
    exact h0
  obtain ⟨v,hv⟩ := Pieces.extend_vector u (atArg K R n x) hk
  let y : Term K R n := Bar.Coind.ofLin (v.comp Q)
  have hy : a • y = x := by
    apply Canonical.ext
    intro b
    exact hv b
  refine ⟨Direct.project L (n+1) j y,⟨m*(l+1),Direct.project_mem L _ _,?_⟩,?_⟩
  · intro i hi
    rw [← Direct.project_smul L (L.power (hr i) (m*(l+1)))]
    suffices hz : r i ^ (m*(l+1)) • y = 0 by rw [hz,map_zero]
    apply Canonical.ext
    intro b
    rw [at_smul,at_zero]
    change v (Q (b * r i ^ (m*(l+1)))) = 0
    apply (congrArg v _).trans (map_zero v)
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [pow_mul]
    exact Ideal.mul_mem_left _ b (Ideal.pow_mem_pow (generator_mem (fun i => r i^m) hi) _)
  rw [← Direct.project_smul L ha,hy,Direct.project_fixed L hm.1]

/-- A linear lift on a fixed homogeneous piece, extended to the ambient
vector space for composition. Only its restriction is used. -/
theorem divide_map (L : Internal U) (hr : ∀ i, r i ∈ U.space d)
    (ha : a ∈ U.space k) (ha0 : a ≠ 0) (S : Finset σ) (n : ℕ) (j : ℤ) :
    ∃ f : Module.End K (Term K R n), ∀ z ∈ terms U r S n (k+j),
      f z ∈ terms U r S n j ∧ a • f z = z := by
  let V := terms U r S n j
  let W := terms U r S n (k+j)
  let u : V →ₗ[K] W :=
    { toFun := fun z => ⟨a • z.val,terms_smul ha z.property rfl⟩
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (smul_comm _ _ _) }
  have hu : Function.Surjective u := by
    intro z
    obtain ⟨y,hy,he⟩ := divide_supported L hr ha ha0 z.property
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  obtain ⟨s,hs⟩ := u.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hu)
  obtain ⟨f,hf⟩ := (V.subtype.comp s).exists_extend
  refine ⟨f,fun z hz => ?_⟩
  let w : W := ⟨z,hz⟩
  have he : f z = (s w).val := LinearMap.congr_fun hf w
  rw [he]
  exact ⟨(s w).property,congrArg Subtype.val (LinearMap.congr_fun hs w)⟩

/-- Equality in the cohomology of the union suffices for the
connecting homomorphism in the enlarged support. -/
theorem connecting [DecidableEq σ] [CharP K 2] (L : Internal U)
    (hr : ∀ i, r i ∈ U.space d) {i : σ} (h0 : r i ≠ 0)
    (hx : x ∈ terms U r S n j)
    (h : r i^m • x ∈ bounds U r S n (amount d m+j)) :
    δ K R n x ∈ bounds U r (insert i S) (n+1) j := by
  cases n with
  | zero =>
    rw [bounds_zero,Submodule.mem_bot] at h
    exact mem_bounds.mpr ⟨x,terms_insert.mpr ⟨hx,m,h⟩,rfl⟩
  | succ n =>
    obtain ⟨y,hy,he⟩ := mem_bounds.mp h
    obtain ⟨z,hz,hu⟩ := divide_supported L hr (L.power (hr i) m) (pow_ne_zero m h0) hy
    refine mem_bounds.mpr ⟨x-δ K R n z,terms_insert.mpr
      ⟨Submodule.sub_mem _ hx (terms_d hz),m,?_⟩,?_⟩
    · rw [smul_sub,← map_smul,hu,he,sub_self]
    rw [map_sub,square K R,sub_zero]

end CanonicalOrbit
