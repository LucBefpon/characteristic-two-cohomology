import CharTwo.VertexDirectLocal

/-!
# The directed colimit universal property

Maps to an arbitrary K-module, in any universe, are naturally identified
with compatible families of maps from the Ext groups. Specializing the
target to K gives the inverse limit description of the graded dual.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
universe v
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m n : ℕ} {j : ℤ}
    {W : Type v} [AddCommGroup W] [Module K W]

def families (U : IndexedAlgebra K R ℤ) (n : ℕ) (j : ℤ) (W : Type v)
    [AddCommGroup W] [Module K W] :
    Submodule K (∀ m, Piece U m n j →ₗ[K] W) where
  carrier := {f | ∀ {m k} (h : m ≤ k) x, f k (transition U h n j x) = f m x}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy _ _ h z => congrArg₂ (· + ·) (hx h z) (hy h z)
  smul_mem' := fun c _ hx _ _ h z => congrArg (c • ·) (hx h z)

abbrev Cocone (U : IndexedAlgebra K R ℤ) (n : ℕ) (j : ℤ) (W : Type v)
    [AddCommGroup W] [Module K W] := ↥(families U n j W)

def restrict (U : IndexedAlgebra K R ℤ) (n : ℕ) (j : ℤ) (W : Type v)
    [AddCommGroup W] [Module K W] :
    (LocalCohomology U n j →ₗ[K] W) →ₗ[K] Cocone U n j W where
  toFun f := ⟨fun m => f.comp (inclusion U m n j),fun h z => congrArg f (compatible h z)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_apply (f : LocalCohomology U n j →ₗ[K] W) (x : Piece U m n j) :
    (restrict U n j W f).val m x = f (inclusion U m n j x) := rfl

theorem hom_ext {f g : LocalCohomology U n j →ₗ[K] W}
    (h : ∀ m x, f (inclusion U m n j x) = g (inclusion U m n j x)) : f = g := by
  apply LinearMap.ext
  intro y
  obtain ⟨k,x,rfl⟩ := represent y
  exact h k x

namespace Cocone
variable (f : Cocone U n j W)

def value (x : LocalCohomology U n j) : W :=
  f.val (represent x).choose (represent x).choose_spec.choose

theorem value_apply (x : Piece U m n j) : f.value (inclusion U m n j x) = f.val m x := by
  let z := inclusion U m n j x
  let k := (represent z).choose
  let y := (represent z).choose_spec.choose
  have hy : inclusion U k n j y = inclusion U m n j x := (represent z).choose_spec.choose_spec
  obtain ⟨l,h,e,he⟩ := (eventual_eq y x).mp hy
  change f.val k y = _
  rw [← f.property h y,← f.property e x,he]

def descend : LocalCohomology U n j →ₗ[K] W where
  toFun := f.value
  map_add' := by
    intro x y
    obtain ⟨m,x,rfl⟩ := represent x
    obtain ⟨k,y,rfl⟩ := represent y
    let h := Nat.le_add_right m k
    let e := Nat.le_add_left k m
    rw [← compatible h x,← compatible e y,← map_add,value_apply,value_apply,value_apply,map_add]
  map_smul' := by
    intro c x
    obtain ⟨m,x,rfl⟩ := represent x
    rw [RingHom.id_apply,←map_smul,value_apply,value_apply,map_smul]

theorem descend_apply (x : Piece U m n j) : f.descend (inclusion U m n j x) = f.val m x :=
  f.value_apply x

end Cocone

/-- Linear universal property for the direct limit, expressed as restriction. -/
def universal (U : IndexedAlgebra K R ℤ) (n : ℕ) (j : ℤ) (W : Type v)
    [AddCommGroup W] [Module K W] :
    (LocalCohomology U n j →ₗ[K] W) ≃ₗ[K] Cocone U n j W where
  toLinearMap := restrict U n j W
  invFun f := f.descend
  left_inv f := hom_ext fun _ x => (restrict U n j W f).descend_apply x
  right_inv f := Subtype.ext (funext fun _ => LinearMap.ext f.descend_apply)

/-- For each cocone there is exactly one linear map extending the given family. -/
theorem isColimit (U : IndexedAlgebra K R ℤ) (n : ℕ) (j : ℤ)
    (f : ∀ m, Piece U m n j →ₗ[K] W)
    (hf : ∀ {m k} (h : m ≤ k) x, f k (transition U h n j x) = f m x) :
    ∃! g : LocalCohomology U n j →ₗ[K] W, ∀ m, g.comp (inclusion U m n j) = f m := by
  let a : Cocone U n j W := ⟨f,hf⟩
  refine ⟨a.descend,fun _ => LinearMap.ext a.descend_apply,?_⟩
  intro g hg
  exact hom_ext fun m x => (LinearMap.congr_fun (hg m) x).trans (a.descend_apply x).symm

end
end CharTwo.Canonical.Direct
