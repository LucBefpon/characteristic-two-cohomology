import CharTwo.VertexDirectProjection
import CharTwo.VertexDirectTransition

/-!
# Comparison with ordinary Ext

The forgetful map from cohomology of homogeneous Hom cochains is
split injective. Its image consists precisely of the ordinary Ext classes
admitting a homogeneous cocycle representative of the given degree.
The retraction works even for cochains of unbounded internal support.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m n : ℕ} {j i : ℤ}

abbrev All (U : IndexedAlgebra K R ℤ) (m n : ℕ) := Ext K R (Source U m) n
abbrev AllZ (U : IndexedAlgebra K R ℤ) (m n : ℕ) := ↥(extCycles K R (Source U m) n)
abbrev AllB (U : IndexedAlgebra K R ℤ) (m n : ℕ) := extBoundaries K R (Source U m) n

def allClass (U : IndexedAlgebra K R ℤ) (m n : ℕ) : AllZ U m n →ₗ[K] All U m n :=
  (AllB U m n).mkQ.restrictScalars K

theorem allClass_surjective (U : IndexedAlgebra K R ℤ) (m n : ℕ) :
    Function.Surjective (allClass U m n) := Submodule.mkQ_surjective (AllB U m n)

def forgetZ (U : IndexedAlgebra K R ℤ) (m n : ℕ) (j : ℤ) :
    Z U m n j →ₗ[K] AllZ U m n where
  toFun z := ⟨z.val,z.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forget_boundary {z : Z U m n j} (hz : z ∈ B U m n j) :
    forgetZ U m n j z ∈ AllB U m n := by
  cases n with
  | zero =>
    rw [B_zero,Submodule.mem_bot] at hz
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y,_,he⟩ := (mem_B z).mp hz
    exact (mem_extBoundaries _).mpr ⟨y,fun a => LinearMap.congr_fun he a⟩

def forget (U : IndexedAlgebra K R ℤ) (m n : ℕ) (j : ℤ) : Piece U m n j →ₗ[K] All U m n :=
  (B U m n j).liftQ ((allClass U m n).comp (forgetZ U m n j)) (fun _ hz =>
    (Submodule.Quotient.mk_eq_zero _).mpr (forget_boundary hz))

theorem forget_ofCycle (z : Z U m n j) :
    forget U m n j (ofCycle U m n j z) = allClass U m n (forgetZ U m n j z) := rfl

variable (L : Internal U)

def selectMap (m n : ℕ) (j : ℤ) : Module.End K (Maps U m n) where
  toFun z := fromValue (project L n j (z 1)) (project_killed L (killed z) j)
  map_add' z w := maps_ext (by
    rw [fromValue_one,LinearMap.add_apply,LinearMap.add_apply,fromValue_one,fromValue_one,map_add])
  map_smul' c z := maps_ext (by
    rw [fromValue_one,RingHom.id_apply,LinearMap.smul_apply,LinearMap.smul_apply,fromValue_one,map_smul])

theorem selectMap_one (z : Maps U m n) (j : ℤ) :
    selectMap L m n j z 1 = project L n j (z 1) := fromValue_one _ _

theorem selectMap_mem (z : Maps U m n) (j : ℤ) : selectMap L m n j z ∈ maps U m n j := by
  rw [mem_maps,selectMap_one]
  exact project_mem L j _

theorem selectMap_d (z : Maps U m n) (j : ℤ) :
    selectMap L m (n+1) j (d U m n z) = d U m n (selectMap L m n j z) := by
  apply maps_ext
  rw [selectMap_one,d_apply,d_apply,selectMap_one,project_d]

def selectZ (m n : ℕ) (j : ℤ) : AllZ U m n →ₗ[K] Z U m n j where
  toFun z := ⟨selectMap L m (n+1) j z.val,selectMap_mem L _ j,LinearMap.mem_ker.mpr (by
    rw [← selectMap_d,show d U m (n+1) z.val = 0 from z.property,map_zero])⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem select_boundary (j : ℤ) {z : AllZ U m n} (hz : z ∈ AllB U m n) :
    selectZ L m n j z ∈ B U m n j := by
  cases n with
  | zero =>
    rw [AllB,extBoundaries,ite_eq_left rfl,Submodule.mem_bot] at hz
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y,he⟩ := (mem_extBoundaries z).mp hz
    have he' : d U m (n+1) y = z.val := LinearMap.ext he
    refine (mem_B _).mpr ⟨selectMap L m (n+1) j y,?_,?_⟩
    · rw [previous_succ]
      exact selectMap_mem L _ _
    rw [←selectMap_d,he']
    rfl

def select (m n : ℕ) (j : ℤ) : All U m n →ₗ[K] Piece U m n j :=
  ((AllB U m n).restrictScalars K).liftQ ((ofCycle U m n j).comp (selectZ L m n j))
    (fun _ hz => (Submodule.Quotient.mk_eq_zero _).mpr (select_boundary L j hz))

theorem select_allClass (z : AllZ U m n) (j : ℤ) :
    select L m n j (allClass U m n z) = ofCycle U m n j (selectZ L m n j z) := rfl

theorem select_forget (x : Piece U m n j) : select L m n j (forget U m n j x) = x := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rw [forget_ofCycle,select_allClass]
  apply congrArg (ofCycle U _ _ _)
  apply Subtype.ext
  apply maps_ext
  exact (selectMap_one L z.val j).trans (project_fixed L ((mem_Z _).mp z.property).1)

theorem select_other (x : Piece U m n j) (h : i ≠ j) : select L m n i (forget U m n j x) = 0 := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rw [forget_ofCycle,select_allClass,← map_zero (ofCycle U m n i)]
  apply congrArg (ofCycle U _ _ _)
  apply Subtype.ext
  apply maps_ext
  exact (selectMap_one L z.val i).trans
    ((project_pure L ((mem_Z _).mp z.property).1 i).trans (ite_eq_right h))

include L in
theorem forget_injective (m n : ℕ) (j : ℤ) : Function.Injective (forget U m n j) :=
  Function.LeftInverse.injective (select_forget L)

theorem mem_piece (x : All U m n) :
    x ∈ (forget U m n j).range ↔ ∃ z : AllZ U m n, z.val ∈ maps U m (n+1) j ∧
      allClass U m n z = x := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ y
    exact ⟨forgetZ U m n j z,z.property.1,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨ofCycle U m n j ⟨z.val,hz,z.property⟩,rfl⟩

def ordinaryEquiv (m n : ℕ) (j : ℤ) : Piece U m n j ≃ₗ[K] (forget U m n j).range :=
  LinearEquiv.ofInjective _ (forget_injective L m n j)

end
end CharTwo.Canonical.Direct
