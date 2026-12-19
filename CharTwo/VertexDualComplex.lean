import CharTwo.CanonicalLocal
import CharTwo.VertexDualDivision

/-!
# Power-annihilated subcomplexes of the canonical resolution

The resolution is exactly the coinduced complex defining the graded
canonical module. For a subset of the parameters, take the homogeneous
vectors killed by the m-th power of each member of the subset.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Canonical
set_option autoImplicit false

variable {σ K R : Type} [Field K] [CommRing R] [Algebra K R]

abbrev Degree (U : IndexedAlgebra K R ℤ) (j : ℤ) (x : R) := x ∈ U.space j

abbrev Term (K R : Type) [Field K] [CommRing R] [Algebra K R] (n : ℕ) := I K R (n+1)

abbrev δ (K R : Type) [Field K] [CommRing R] [Algebra K R] (n : ℕ) :
    Term K R n →ₗ[R] Term K R (n+1) := differential K R (n+1)

variable (U : IndexedAlgebra K R ℤ) (r : σ → R) (S : Finset σ) (m n : ℕ) (j : ℤ)

def stage : Submodule K (Term K R n) where
  carrier := {x | x ∈ homogeneous U (n+1) j ∧ ∀ i ∈ S, r i^m • x = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => smul_zero _⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1,fun i hi => by
    rw [smul_add,hx.2 i hi,hy.2 i hi,add_zero]⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem _ c hx.1,fun i hi => by
    rw [← IsScalarTower.algebraMap_smul R c x,smul_comm,hx.2 i hi,smul_zero]⟩

def boundary : Submodule K (Term K R n) :=
  match n with
  | 0 => ⊥
  | k+1 => (stage U r S m k j).map ((δ K R k).restrictScalars K)

def closed : Submodule K (Term K R n) :=
  stage U r S m n j ⊓ LinearMap.ker ((δ K R n).restrictScalars K)

variable {U r S m n j} {x y : Term K R n} {l : ℕ} {i p : ℤ}

theorem mem_closed : x ∈ closed U r S m n j ↔ x ∈ stage U r S m n j ∧ δ K R n x = 0 := Iff.rfl

theorem boundary_zero : boundary U r S m 0 j = ⊥ := rfl

theorem mem_boundary {x : Term K R (n+1)} : x ∈ boundary U r S m (n+1) j ↔
    ∃ y ∈ stage U r S m n j, δ K R n y = x := Iff.rfl

theorem stage_d (hx : x ∈ stage U r S m n j) : δ K R n x ∈ stage U r S m (n+1) j :=
  ⟨homogeneous_d U hx.1,fun a ha => by rw [← map_smul,hx.2 a ha,map_zero]⟩

theorem boundary_closed [CharP K 2] (hx : x ∈ boundary U r S m n j) :
    x ∈ closed U r S m n j := by
  cases n with
  | zero =>
    rw [boundary_zero,Submodule.mem_bot] at hx
    rw [hx]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y,hy,rfl⟩ := mem_boundary.mp hx
    exact mem_closed.mpr ⟨stage_d hy,square K R _ _⟩

theorem stage_mono (h : m ≤ l) (hx : x ∈ stage U r S m n j) :
    x ∈ stage U r S l n j := by
  refine ⟨hx.1,fun a ha => ?_⟩
  rw [← Nat.sub_add_cancel h,pow_add,mul_smul,hx.2 a ha,smul_zero]

theorem boundary_mono (h : m ≤ l) (hx : x ∈ boundary U r S m n j) :
    x ∈ boundary U r S l n j := by
  cases n with
  | zero => exact hx
  | succ n =>
    obtain ⟨y,hy,rfl⟩ := mem_boundary.mp hx
    exact mem_boundary.mpr ⟨y,stage_mono h hy,rfl⟩

theorem closed_mono (h : m ≤ l) (hx : x ∈ closed U r S m n j) :
    x ∈ closed U r S l n j :=
  mem_closed.mpr ⟨stage_mono h hx.1,(mem_closed.mp hx).2⟩

theorem stage_smul {a : R} (ha : a ∈ U.space i) (hx : x ∈ stage U r S m n j)
    (he : i+j = p) : a • x ∈ stage U r S m n p :=
  ⟨he ▸ homogeneous_smul U ha hx.1,fun b hb => by rw [smul_comm,hx.2 b hb,smul_zero]⟩

theorem boundary_smul {a : R} (ha : a ∈ U.space i) (hx : x ∈ boundary U r S m n j)
    (he : i+j = p) : a • x ∈ boundary U r S m n p := by
  cases n with
  | zero =>
    rw [boundary_zero,Submodule.mem_bot] at hx
    rw [hx,smul_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y,hy,rfl⟩ := mem_boundary.mp hx
    exact mem_boundary.mpr ⟨a • y,stage_smul ha hy he,map_smul _ _ _⟩

theorem closed_smul {a : R} (ha : a ∈ U.space i) (hx : x ∈ closed U r S m n j)
    (he : i+j = p) : a • x ∈ closed U r S m n p :=
  mem_closed.mpr ⟨stage_smul ha hx.1 he,by rw [map_smul,(mem_closed.mp hx).2,smul_zero]⟩

theorem stage_insert [DecidableEq σ] {a : σ} :
    x ∈ stage U r (insert a S) m n j ↔ x ∈ stage U r S m n j ∧ r a^m • x = 0 := by
  refine ⟨fun h => ⟨⟨h.1,fun b hb => h.2 b (Finset.mem_insert_of_mem hb)⟩,
    h.2 a (Finset.mem_insert_self _ _)⟩,?_⟩
  rintro ⟨h,he⟩
  refine ⟨h.1,fun b hb => ?_⟩
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact he
  exact h.2 b hb

end CharTwo.Vertex.Duality
