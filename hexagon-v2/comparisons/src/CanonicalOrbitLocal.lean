import CanonicalOrbitStep

/-! # The fraction description in the release's local cohomology groups -/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality
set_option autoImplicit false

variable {K R σ : Type} [Field K] [CommRing R] [Algebra K R] [Fintype σ]
    {U : IndexedAlgebra K R ℤ} {r : σ → R}
    {d n m l : ℕ} {j k q : ℤ} {x a : R}

variable [IsNoetherianRing R] (M : Residues U r Finset.univ d n)
    (L : Internal U) (hs : Vertex.Free.System K (Degree U) d r)

include L hs in
theorem class_zero {z : cycles U n j} :
    cls U n j z = 0 ↔ z.val ∈ bounds U r Finset.univ n j := by
  rw [cls_zero_iff]
  cases n with
  | zero =>
    rw [bounds_zero,Submodule.mem_bot,incoming_zero]
    constructor
    · rintro ⟨y,hy,he⟩
      rw [Submodule.mem_bot] at hy
      rw [hy,map_zero] at he
      exact he.symm
    intro hz
    exact ⟨0,Submodule.zero_mem _,(map_zero _).trans hz.symm⟩
  | succ n =>
    rw [mem_bounds,incoming_succ]
    simp only [support_iff L hs]

include L hs in
theorem class_eq {z y : cycles U n j} :
    cls U n j z = cls U n j y ↔ z.val-y.val ∈ bounds U r Finset.univ n j := by
  rw [← sub_eq_zero,← map_sub,class_zero L hs]
  rfl

/-- The component of the class with numerator x and exponent m
in degree j. This accepts inhomogeneous numerators. -/
def numCycle (m : ℕ) (j : ℤ) : R →ₗ[K] cycles U n j where
  toFun x := ⟨M.rep m (L.proj (j+shift d m n) x), by
    obtain ⟨h,h'⟩ := M.cycle (L.homogeneous (j+shift d m n) x)
    exact (mem_cycles U).mpr ⟨(support_iff L hs).mp h,h'⟩⟩
  map_add' x y := Subtype.ext
    ((congrArg (M.rep m) (map_add (L.proj _) x y)).trans (map_add _ _ _))
  map_smul' c x := Subtype.ext
    ((congrArg (M.rep m) (L.smul c _ x)).trans (map_smul _ _ _))

def fraction (m : ℕ) (j : ℤ) : R →ₗ[K] LocalCohomology U n j :=
  (cls U n j).comp (numCycle M L hs m j)

theorem numCycle_val (m : ℕ) (j : ℤ) (x : R) :
    (numCycle M L hs m j x).val = M.rep m (L.proj (j+shift d m n) x) := rfl

theorem fraction_apply (m : ℕ) (j : ℤ) (x : R) :
    fraction M L hs m j x = cls U n j (numCycle M L hs m j x) := rfl

theorem fraction_proj (m : ℕ) (j : ℤ) (x : R) :
    fraction M L hs m j (L.proj (j+shift d m n) x) = fraction M L hs m j x := by
  apply congrArg (cls U n j)
  apply Subtype.ext
  rw [numCycle_val,numCycle_val,L.fixed (L.homogeneous _ _)]

theorem fraction_onto (z : LocalCohomology U n j) (b : ℕ) :
    ∃ m ≥ b, ∃ x : R, fraction M L hs m j x = z := by
  obtain ⟨z,rfl⟩ := cls_surjective U _ _ z
  obtain ⟨h,h'⟩ := (mem_cycles U).mp z.property
  obtain ⟨m,hm,x,hx,he⟩ := M.onto ((support_iff L hs).mpr h) h' b
  refine ⟨m,hm,x,Eq.symm ((class_eq L hs).mpr ?_)⟩
  rw [numCycle_val,L.fixed hx]
  exact he

theorem fraction_kill (j : ℤ) (h : x ∈ powerIdeal r Finset.univ m) :
    fraction M L hs m j x = 0 := by
  rw [fraction_apply,class_zero L hs,numCycle_val]
  exact M.kill (L.homogeneous _ _) (power_projection L hs.degree h _)

theorem fraction_detect (h : fraction M L hs m j x = 0) :
    ∃ t : ℕ, (∏ h, r h)^t * L.proj (j+shift d m n) x ∈ powerIdeal r Finset.univ (m+t) := by
  rw [fraction_apply,class_zero L hs,numCycle_val] at h
  exact M.detect (L.homogeneous _ _) h

theorem fraction_advance (j : ℤ) (m : ℕ) (x : R) :
    fraction M L hs (m+1) j ((∏ h, r h)*x) = fraction M L hs m j x := by
  rw [eq_comm,fraction_apply,fraction_apply,class_eq L hs,numCycle_val,numCycle_val,
    L.times (prod_mem L hs.degree M.card),shift_next,← add_assoc,add_sub_cancel_right]
  exact M.advance (L.homogeneous _ _)

theorem fraction_mul (a : U.space k) (e : k+j = q) (m : ℕ) (x : R) :
    localMul n a e (fraction M L hs m j x) = fraction M L hs m q (a.val*x) := by
  rw [fraction_apply,localMul_cls,fraction_apply,class_eq L hs]
  change a.val • (numCycle M L hs m j x).val - (numCycle M L hs m q (a.val*x)).val ∈ _
  rw [numCycle_val,numCycle_val,L.times a.property,
    show q+shift d m n-k = j+shift d m n by omega,← e]
  exact M.multiply (L.homogeneous _ _) a.property

omit [IsNoetherianRing R] in
theorem push {E : Type} [AddCommGroup E] [Module K E]
    {F : ℕ → R →ₗ[K] E} {p : R} (h : ∀ m : ℕ, 0 < m → ∀ x, F (m+1) (p*x) = F m x)
    (hm : 0 < m) (l : ℕ) (x : R) : F (m+l) (p^l*x) = F m x := by
  induction l with
  | zero => rw [Nat.add_zero,pow_zero,one_mul]
  | succ l ih => rw [Nat.add_succ,pow_succ',mul_assoc,h _ (by omega),ih]

theorem fraction_push (j : ℤ) (hm : 0 < m) (l : ℕ) (x : R) :
    fraction M L hs (m+l) j ((∏ h, r h)^l*x) = fraction M L hs m j x :=
  push (F := fun m => fraction M L hs m j) (fun m _ => fraction_advance M L hs j m) hm l x

theorem fraction_zero_iff (hm : 0 < m) :
    fraction M L hs m j x = 0 ↔
      ∃ t : ℕ, (∏ h, r h)^t * L.proj (j+shift d m n) x ∈ powerIdeal r Finset.univ (m+t) := by
  refine ⟨fraction_detect M L hs,?_⟩
  rintro ⟨t,ht⟩
  rw [← fraction_proj,← fraction_push M L hs j hm t]
  exact fraction_kill M L hs _ ht

/-- Assemble a compatible family on numerator spaces. The criterion uses
membership in power ideals, not the kernel of a fixed residue quotient. -/
theorem realize {F : ℕ → R →ₗ[K] K}
    (hstep : ∀ m : ℕ, 0 < m → ∀ x, F (m+1) ((∏ i, r i)*x) = F m x)
    (hzero : ∀ m : ℕ, 0 < m → ∀ x ∈ powerIdeal r Finset.univ m, F m x = 0)
    (hproj : ∀ m : ℕ, 0 < m → ∀ x, F m (L.proj (j+shift d m n) x) = F m x) :
    ∃ w : Module.Dual K (LocalCohomology U n j), ∀ m : ℕ, 0 < m →
      ∀ x, w (fraction M L hs m j x) = F m x := by
  have ker (m : ℕ) (hm : 0 < m) (x y : R)
      (he : fraction M L hs m j x = fraction M L hs m j y) : F m x = F m y := by
    rw [← sub_eq_zero,← map_sub] at he ⊢
    obtain ⟨l,hl⟩ := fraction_detect M L hs he
    rw [← hproj m hm,← push hstep hm l]
    exact hzero _ (by omega) _ hl
  have agree (m l : ℕ) (hm : 0 < m) (hl : 0 < l) (x y : R)
      (he : fraction M L hs m j x = fraction M L hs l j y) : F m x = F l y := by
    rw [← push hstep hm l,← push hstep hl m,Nat.add_comm l m]
    apply ker _ (by omega)
    rw [fraction_push M L hs j hm,Nat.add_comm m l,fraction_push M L hs j hl,he]
  choose f hf g hg using fun z : LocalCohomology U n j => fraction_onto M L hs z 1
  let w (z : LocalCohomology U n j) := F (f z) (g z)
  have hw (m : ℕ) (hm : 0 < m) (x : R) : w (fraction M L hs m j x) = F m x :=
    agree _ _ (hf _) hm _ x (hg _)
  refine ⟨⟨⟨w,?_⟩,?_⟩,hw⟩
  · intro z y
    obtain ⟨m,hm,x,rfl⟩ := fraction_onto M L hs z 1
    obtain ⟨l,hl,u,rfl⟩ := fraction_onto M L hs y m
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hl
    subst l
    rw [← fraction_push M L hs j hm t,← map_add,hw _ (by omega),
      hw _ (by omega),hw _ (by omega),map_add]
  intro c z
  obtain ⟨m,hm,x,rfl⟩ := fraction_onto M L hs z 1
  change w (c • fraction M L hs m j x) = c • w (fraction M L hs m j x)
  rw [← map_smul,hw m hm,hw m hm,map_smul]

end CanonicalOrbit
