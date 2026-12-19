import CharTwo.VertexGradedAssemble

/-!
# Injectivity of the homogeneous coinduced terms

Evaluation at the unit converts graded module maps into families
of vector-space maps. Conversely such a family gives the graded
map by evaluating at every homogeneous scalar, then assembling.
-/

noncomputable section
namespace CharTwo.Canonical
set_option autoImplicit false

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

abbrev cochains (U : IndexedAlgebra K R ℤ) (n : ℕ) : Pieces U where
  env := term K R n
  part := homogeneous U n
  mul := homogeneous_smul U

variable {U : IndexedAlgebra K R ℤ}

def evalUnit (U : IndexedAlgebra K R ℤ) (n : ℕ) (j : ℤ) :
    (cochains U (n+1)).part j →ₗ[K] (cochains U n).part j where
  toFun x := ⟨atArg K R n x.val 1,by
    simpa only [add_zero] using (homogeneous_succ U).mp x.property 0 1 U.one⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Internal

variable (G : Internal U) {Y : Pieces U} {n : ℕ}
    (g : ∀ j, Y.part j →ₗ[K] (cochains U n).part j)

def adjointValue (j : ℤ) (x : Y.part j) : I K R (n+1) :=
  Bar.Coind.ofLin (G.assemble (fun i =>
    (homogeneous U n (i+j)).subtype.comp ((g (i+j)).comp (Y.scaleLeft x i))))

theorem adjoint_at (j : ℤ) (x : Y.part j) {i : ℤ} (a : U.space i) :
    atArg K R n (G.adjointValue g j x) a.val = (g (i+j) (Y.scale a j x)).val :=
  G.assemble_apply (fun i =>
    (homogeneous U n (i+j)).subtype.comp ((g (i+j)).comp (Y.scaleLeft x i))) a

theorem adjoint_mem (j : ℤ) (x : Y.part j) :
    G.adjointValue g j x ∈ homogeneous U (n+1) j := by
  intro i a ha
  rw [G.adjoint_at g j x (⟨a,ha⟩ : U.space i), add_comm j]
  exact (g (i+j) (Y.scale ⟨a,ha⟩ j x)).property

def adjointDegree (j : ℤ) : Y.part j →ₗ[K] (cochains U (n+1)).part j where
  toFun x := ⟨G.adjointValue g j x,G.adjoint_mem g j x⟩
  map_add' x y := by
    apply Subtype.ext
    change G.adjointValue g j (x+y) = G.adjointValue g j x + G.adjointValue g j y
    apply G.coind_ext
    intro i a
    rw [at_add,G.adjoint_at,G.adjoint_at,G.adjoint_at,map_add,map_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    change G.adjointValue g j (c • x) = c • G.adjointValue g j x
    apply G.coind_ext
    intro i a
    rw [at_scalar,G.adjoint_at,G.adjoint_at,map_smul,map_smul]
    rfl

theorem adjoint_congr {i k : ℤ} (e : i = k) (x : Y.part i) (y : Y.part k)
    (h : x.val = y.val) : (g i x).val = (g k y).val := by
  subst k
  rw [Subtype.ext h]

def adjoint : Y.Hom (cochains U (n+1)) where
  app := G.adjointDegree g
  commute := by
    intro k j b y
    apply Subtype.ext
    change G.adjointValue g (k+j) (Y.scale b j y) = b.val • G.adjointValue g j y
    apply G.coind_ext
    intro i a
    rw [at_smul,G.adjoint_at,
      G.adjoint_at g j y (⟨a.val*b.val,U.mul a.property b.property⟩ : U.space (i+k))]
    exact adjoint_congr g (add_assoc i k j).symm _ _ (mul_smul _ _ _).symm

include G in
theorem graded_injective (n : ℕ) : (cochains U (n+1)).Injective := by
  intro X Y u f h
  have hk (j : ℤ) : LinearMap.ker (u.app j) ≤
      LinearMap.ker ((evalUnit U n j).comp (f.app j)) := by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp (h j hx),map_zero]
  choose g hg using fun j => Pieces.extend_vector (u.app j)
    ((evalUnit U n j).comp (f.app j)) (hk j)
  refine ⟨G.adjoint g,fun j x => ?_⟩
  apply Subtype.ext
  change G.adjointValue g j (u.app j x) = (f.app j x).val
  apply G.coind_ext
  intro i a
  rw [G.adjoint_at,←u.commute,hg,LinearMap.comp_apply,f.commute]
  change atArg K R n (a.val • (f.app j x).val) 1 = _
  rw [at_smul,one_mul]

end Internal
end CharTwo.Canonical
