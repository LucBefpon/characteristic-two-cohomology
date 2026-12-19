import CharTwo.VertexDirectAction
import CharTwo.VertexDirectCompatibility

/-!
# The action on ordinary Ext and its internal degrees

The action on ordinary Ext is induced by the same conjugation of the
actual Hom complex. Its restrictions to the homogeneous components yield
the action on the colimit.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    (h : Graded U X) (g : G.Point K) {m k n : ℕ} {j : ℤ}

def allActZ (m n : ℕ) : Module.End K (AllZ U m n) where
  toFun z := ⟨conjugate h g m (n+1) z.val,(mem_extCycles _).mpr fun a => by
    rw [conjugate_apply,←action_d,(mem_extCycles z.val).mp z.property,map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem allActZ_one (z : AllZ U m n) :
    (allActZ h g m n z).val 1 = action X g (n+1) (z.val 1) := conjugate_one _ _ _

theorem allActZ_boundary {z : AllZ U m n} (hz : z ∈ AllB U m n) :
    allActZ h g m n z ∈ AllB U m n := by
  cases n with
  | zero =>
    rw [AllB,extBoundaries,ite_eq_left rfl,Submodule.mem_bot] at hz
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y,he⟩ := (mem_extBoundaries z).mp hz
    refine (mem_extBoundaries _).mpr ⟨conjugate h g m (n+1) y,fun a => ?_⟩
    rw [conjugate_apply,←action_d,he]
    rfl

def allActMap (m n : ℕ) : Module.End K (All U m n) :=
  ((AllB U m n).restrictScalars K).liftQ ((allClass U m n).comp (allActZ h g m n))
    (fun _ hz => (Submodule.Quotient.mk_eq_zero _).mpr (allActZ_boundary h g hz))

theorem allActMap_apply (z : AllZ U m n) :
    allActMap h g m n (allClass U m n z) = allClass U m n (allActZ h g m n z) := rfl

def allAct (h : Graded U X) (m n : ℕ) : G.Point K →* Module.End K (All U m n) where
  toFun g := allActMap h g m n
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := allClass_surjective U _ _ x
    rw [allActMap_apply,one_apply_eq_self]
    exact congrArg (allClass U m n)
      (Subtype.ext (maps_ext ((allActZ_one h 1 z).trans (action_one X _ _))))
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := allClass_surjective U _ _ x
    rw [mul_apply_eq_comp,allActMap_apply,allActMap_apply,allActMap_apply]
    apply congrArg (allClass U m n)
    apply Subtype.ext
    apply maps_ext
    rw [allActZ_one,allActZ_one,allActZ_one,action_mul]

theorem allAct_apply (z : AllZ U m n) :
    allAct h m n g (allClass U m n z) = allClass U m n (allActZ h g m n z) := rfl

theorem allAct_smul (a : R) (x : All U m n) :
    allAct h m n g (a • x) = X.act g a • allAct h m n g x := by
  obtain ⟨z,rfl⟩ := allClass_surjective U _ _ x
  suffices he : allActZ h g m n (a • z) = X.act g a • allActZ h g m n z from
    congrArg (allClass U m n) he
  apply Subtype.ext
  apply maps_ext
  rw [allActZ_one]
  change action X g (n+1) (a • z.val 1) = X.act g a • (allActZ h g m n z).val 1
  rw [allActZ_one,action_smul]

theorem allTransition_act (e : m ≤ k) (x : All U m n) :
    allTransition U e n (allAct h m n g x) = allAct h k n g (allTransition U e n x) := by
  obtain ⟨z,rfl⟩ := allClass_surjective U _ _ x
  rw [allAct_apply,allTransition_allClass,allTransition_allClass,allAct_apply]
  apply congrArg (allClass U _ _)
  apply Subtype.ext
  apply maps_ext
  rw [allPull_apply,map_one (reduction U e),allActZ_one,allActZ_one,allPull_apply,map_one (reduction U e)]

theorem forget_act (x : Piece U m n j) :
    forget U m n j (act h m n j g x) = allAct h m n g (forget U m n j x) := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rfl

theorem degree_act {x : All U m n} (hx : x ∈ (forget U m n j).range) :
    allAct h m n g x ∈ (forget U m n j).range := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨act h m n j g y,forget_act h g y⟩

theorem degreeInclusion_act (L : Internal U) (x : Degree U m n j) :
    degreeInclusion L m n j ⟨allAct h m n g x.val,degree_act h g x.property⟩ =
      h.localAction g n j (degreeInclusion L m n j x) := by
  obtain ⟨y,rfl⟩ := (ordinaryEquiv L m n j).surjective x
  have he : (⟨allAct h m n g (ordinaryEquiv L m n j y).val,degree_act h g
      (ordinaryEquiv L m n j y).property⟩ : Degree U m n j) =
      ordinaryEquiv L m n j (act h m n j g y) :=
    Subtype.ext (forget_act h g y).symm
  rw [he,degreeInclusion_apply,degreeInclusion_apply,inclusion_act]

end
end CharTwo.Canonical.Direct
