import CharTwo.CanonicalLocal

/-!
# Homogeneous components, maps and sections with support

A system of components denotes their external graded sum. Only the
indicated components of the ambient module and the action of homogeneous
scalars are used. In particular the ambient module may also have vectors
with infinitely many nonzero degrees, as it does for coinduction.
-/

noncomputable section
namespace CharTwo.Canonical
set_option autoImplicit false

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

structure Pieces (U : IndexedAlgebra K R ℤ) where
  env : Space K R
  part : ℤ → Submodule K env.V
  mul : ∀ {i j : ℤ} {a : R} {x : env.V}, a ∈ U.space i → x ∈ part j → a • x ∈ part (i+j)

namespace Pieces

variable {U : IndexedAlgebra K R ℤ} (M : Pieces U) {i j p : ℤ}

def scaleTo (a : U.space i) (e : i+j = p) : M.part j →ₗ[K] M.part p where
  toFun x := ⟨a.val • x.val, e ▸ M.mul a.property x.property⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' c x := Subtype.ext (by
    change a.val • c • x.val = c • a.val • x.val
    rw [← IsScalarTower.algebraMap_smul R c x.val,
      ← IsScalarTower.algebraMap_smul R c (a.val • x.val), smul_comm])

abbrev scale (a : U.space i) (j : ℤ) := M.scaleTo (j := j) a rfl

def scaleLeft (x : M.part j) (i : ℤ) : U.space i →ₗ[K] M.part (i+j) where
  toFun a := M.scale a j x
  map_add' _ _ := Subtype.ext (add_smul _ _ _)
  map_smul' c a := Subtype.ext (smul_assoc c a.val x.val)

structure Hom (N : Pieces U) where
  app : ∀ j, M.part j →ₗ[K] N.part j
  commute : ∀ {i j : ℤ} (a : U.space i) (x : M.part j),
    app (i+j) (M.scale a j x) = N.scale a j (app j x)

def ident : M.Hom M where
  app _ := LinearMap.id
  commute _ _ := rfl

/-- Extension along a graded map on which the given map kills the kernel.
For monomorphisms the kernel condition is automatic. -/
def Injective : Prop := ∀ (X Y : Pieces U) (u : X.Hom Y) (f : X.Hom M),
    (∀ j, LinearMap.ker (u.app j) ≤ LinearMap.ker (f.app j)) →
    ∃ g : Y.Hom M, ∀ j x, g.app j (u.app j x) = f.app j x

/-- Injectivity tested on degreewise monomorphisms. -/
def MonoInjective : Prop := ∀ (X Y : Pieces U) (u : X.Hom Y) (f : X.Hom M),
    (∀ j, Function.Injective (u.app j)) →
    ∃ g : Y.Hom M, ∀ j x, g.app j (u.app j x) = f.app j x

variable {M} {N P : Pieces U}

namespace Hom

theorem commuteTo (f : M.Hom N) (a : U.space i) (e : i+j = p) (x : M.part j) :
    f.app p (M.scaleTo a e x) = N.scaleTo a e (f.app j x) := by
  subst p
  exact f.commute a x

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  app j := (g.app j).comp (f.app j)
  commute a x := by rw [LinearMap.comp_apply,f.commute,g.commute,LinearMap.comp_apply]

def zero (M N : Pieces U) : M.Hom N where
  app _ := 0
  commute _ _ := (map_zero _).symm

def sub (f g : M.Hom N) : M.Hom N where
  app j := f.app j - g.app j
  commute a x := by rw [LinearMap.sub_apply,f.commute,g.commute,LinearMap.sub_apply,map_sub]

end Hom

variable (M)

/-- Annihilation by a specified power of the irrelevant ideal. -/
def Killed (m : ℕ) (x : M.env.V) : Prop := ∀ a ∈ (irrelevant U)^m, a • x = 0

theorem killed_zero (x : M.env.V) : M.Killed 0 x ↔ x = 0 := by
  constructor
  · intro h
    simpa only [one_smul] using h 1 (by rw [pow_zero,Ideal.one_eq_top];trivial)
  rintro rfl a _
  exact smul_zero a

theorem killed_succ (m : ℕ) (x : M.env.V) : M.Killed (m+1) x ↔
    ∀ i : ℤ, 0 < i → ∀ a ∈ U.space i, M.Killed m (a • x) := by
  constructor
  · intro h i hi a ha b hb
    rw [← mul_smul]
    apply h
    rw [pow_succ]
    exact Ideal.mul_mem_mul hb (Ideal.subset_span ⟨i,hi,ha⟩)
  intro h
  change (irrelevant U)^(m+1) ≤
    (LinearMap.ker (LinearMap.toSpanSingleton R M.env.V x) : Ideal R)
  rw [pow_succ,Ideal.mul_le]
  intro b hb a ha
  change a ∈ Submodule.span R {x | ∃ j : ℤ, 0 < j ∧ x ∈ U.space j} at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,hi,ha⟩ := ha
    change (b*a) • x = 0
    rw [mul_smul]
    exact h i hi a ha b hb
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add a c _ _ h₁ h₂ =>
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul c a _ ih =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ c ih

def supported (j : ℤ) : Submodule K (M.part j) where
  carrier := {x | ∃ m, M.Killed m x.val}
  zero_mem' := ⟨0, (M.killed_zero _).mpr rfl⟩
  add_mem' := by
    rintro x y ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q, fun a ha => ?_⟩
    rw [Submodule.coe_add,smul_add, hp a (Ideal.pow_le_pow_right (by omega : p ≤ p+q) ha),
      hq a (Ideal.pow_le_pow_right (by omega : q ≤ p+q) ha), add_zero]
  smul_mem' := by
    rintro c x ⟨p,hp⟩
    refine ⟨p, fun a ha => ?_⟩
    rw [Submodule.coe_smul_of_tower,← IsScalarTower.algebraMap_smul R c x.val,
      smul_comm a (algebraMap K R c), hp a ha, smul_zero]

theorem scale_supported (a : U.space i) (e : i+j = p) {x : M.part j} (hx : x ∈ M.supported j) :
    M.scaleTo a e x ∈ M.supported p := by
  obtain ⟨m,hm⟩ := hx
  refine ⟨m, fun b hb => ?_⟩
  change b • a.val • x.val = 0
  rw [smul_comm,hm b hb,smul_zero]

variable {M}

theorem Hom.killed (f : M.Hom N) (m : ℕ) {j : ℤ} (x : M.part j) (h : M.Killed m x.val) :
    N.Killed m (f.app j x).val := by
  induction m generalizing j with
  | zero =>
    rw [M.killed_zero] at h
    rw [N.killed_zero,show x = 0 from Subtype.ext h,map_zero]
    rfl
  | succ m ih =>
    rw [M.killed_succ] at h
    rw [N.killed_succ]
    intro i hi a ha
    have r := ih (M.scale ⟨a,ha⟩ j x) (h i hi a ha)
    rw [f.commute] at r
    exact r

theorem Hom.supported (f : M.Hom N) {x : M.part j} (h : x ∈ M.supported j) :
    f.app j x ∈ N.supported j := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,f.killed m x hm⟩

end Pieces
end CharTwo.Canonical
