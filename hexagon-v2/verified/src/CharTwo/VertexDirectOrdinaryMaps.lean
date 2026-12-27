import CharTwo.VertexDirectOrdinary
import CharTwo.VertexDirectColimit

/-!
# The ordinary Ext pullbacks and their homogeneous subspaces

The transition map acts on ungraded Ext by quotient pullback.
The inclusion of the internal-degree summand commutes with this map.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m k l n : ℕ} {j : ℤ}

def allPull (U : IndexedAlgebra K R ℤ) (h : m ≤ k) (n : ℕ) :
    AllZ U m n →ₗ[K] AllZ U k n where
  toFun z := ⟨z.val.comp (reduction U h).toLinearMap,(mem_extCycles _).mpr
    (fun x => (mem_extCycles z.val).mp z.property (reduction U h x))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem allPull_apply (h : m ≤ k) (z : AllZ U m n) (a : Source U k) :
    (allPull U h n z).val a = z.val (reduction U h a) := rfl

theorem allPull_boundary (h : m ≤ k) {z : AllZ U m n} (hz : z ∈ AllB U m n) :
    allPull U h n z ∈ AllB U k n := by
  cases n with
  | zero =>
    rw [AllB,extBoundaries,ite_eq_left rfl,Submodule.mem_bot] at hz
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y,he⟩ := (mem_extBoundaries z).mp hz
    exact (mem_extBoundaries _).mpr
      ⟨y.comp (reduction U h).toLinearMap,fun a => he (reduction U h a)⟩

def allTransition (U : IndexedAlgebra K R ℤ) (h : m ≤ k) (n : ℕ) : All U m n →ₗ[K] All U k n :=
  ((AllB U m n).restrictScalars K).liftQ ((allClass U k n).comp (allPull U h n))
    (fun _ hz => (Submodule.Quotient.mk_eq_zero _).mpr (allPull_boundary h hz))

theorem allTransition_allClass (h : m ≤ k) (z : AllZ U m n) :
    allTransition U h n (allClass U m n z) = allClass U k n (allPull U h n z) := rfl

theorem allTransition_id (x : All U m n) : allTransition U le_rfl n x = x := by
  obtain ⟨z,rfl⟩ := allClass_surjective U m n x
  rw [allTransition_allClass]
  apply congrArg (allClass U m n)
  apply Subtype.ext
  apply maps_ext
  rw [allPull_apply,map_one]

theorem allTransition_comp (h : m ≤ k) (e : k ≤ l) (x : All U m n) :
    allTransition U e n (allTransition U h n x) = allTransition U (h.trans e) n x := by
  obtain ⟨z,rfl⟩ := allClass_surjective U m n x
  rw [allTransition_allClass,allTransition_allClass,allTransition_allClass]
  apply congrArg (allClass U l n)
  apply Subtype.ext
  apply maps_ext
  rw [allPull_apply,allPull_apply,allPull_apply,map_one (reduction U e),
    map_one (reduction U h),map_one (reduction U (h.trans e))]

theorem transition_forget (h : m ≤ k) (x : Piece U m n j) :
    allTransition U h n (forget U m n j x) = forget U k n j (transition U h n j x) := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rfl

theorem transition_select (L : Internal U) (h : m ≤ k) (j : ℤ) (x : All U m n) :
    select L k n j (allTransition U h n x) = transition U h n j (select L m n j x) := by
  obtain ⟨z,rfl⟩ := allClass_surjective U _ _ x
  rw [allTransition_allClass,select_allClass,select_allClass,transition_ofCycle]
  apply congrArg (ofCycle U _ _ _)
  apply Subtype.ext
  apply maps_ext
  rw [pull_cycle_one]
  change selectMap L k (n+1) j (allPull U h n z).val 1 = selectMap L m (n+1) j z.val 1
  rw [selectMap_one,selectMap_one,allPull_apply,map_one]

abbrev Degree (U : IndexedAlgebra K R ℤ) (m n : ℕ) (j : ℤ) := ↥(forget U m n j).range

def degreeMap (U : IndexedAlgebra K R ℤ) (h : m ≤ k) (n : ℕ) (j : ℤ) :
    Degree U m n j →ₗ[K] Degree U k n j :=
  (allTransition U h n).restrict (by
    rintro _ ⟨z,rfl⟩
    exact ⟨transition U h n j z,(transition_forget h z).symm⟩)

theorem degreeMap_apply (h : m ≤ k) (x : Degree U m n j) :
    (degreeMap U h n j x).val = allTransition U h n x.val := rfl

theorem ordinaryEquiv_transition (L : Internal U) (h : m ≤ k) (x : Piece U m n j) :
    degreeMap U h n j (ordinaryEquiv L m n j x) =
      ordinaryEquiv L k n j (transition U h n j x) := Subtype.ext (transition_forget h x)

end
end CharTwo.Canonical.Direct
