import CharTwo.VertexDirectColimit

/-!
# Multiplication on the colimit of Ext

On Hom cochains the map is multiplication in the target resolution.
R-linearity identifies this with precomposition by multiplication in the
source quotient. Both operations induce the stated local cohomology action.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m k n : ℕ} {i j p : ℤ}

def scale (m : ℕ) (a : U.space i) (e : i+j = p) : Chain U m m j p where
  map n := {
    toFun z := a.val • z
    map_add' _ _ := smul_add _ _ _
    map_smul' c z := LinearMap.ext fun b => by
      change a.val • c • z b = c • a.val • z b
      rw [← IsScalarTower.algebraMap_smul R c (z b),
        ← IsScalarTower.algebraMap_smul R c (a.val • z b),smul_comm] }
  grade hz := (mem_maps _).mpr (e ▸ homogeneous_smul U a.property ((mem_maps _).mp hz))
  commute n z := LinearMap.ext fun b => map_smul (differential K R n) a.val (z b)

theorem scale_apply (a : U.space i) (e : i+j = p) (z : Maps U m n) (b : Source U m) :
    (scale m a e).map n z b = a.val • z b := rfl

theorem scale_source (a : U.space i) (e : i+j = p) (z : Maps U m n) (b : Source U m) :
    (scale m a e).map n z b = z (quotient U m a.val * b) := by
  rw [scale_apply,← map_smul]
  exact congrArg z (Algebra.smul_def _ _)

def multiply (m n : ℕ) (a : U.space i) (e : i+j = p) :
    Piece U m n j →ₗ[K] Piece U m n p := (scale m a e).induced n

theorem multiply_ofCycle (a : U.space i) (e : i+j = p) (z : Z U m n j) :
    multiply m n a e (ofCycle U m n j z) = ofCycle U m n p ((scale m a e).cycle n z) := rfl

theorem transition_mul (h : m ≤ k) (a : U.space i) (e : i+j = p) (x : Piece U m n j) :
    transition U h n p (multiply m n a e x) = multiply k n a e (transition U h n j x) := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rw [multiply_ofCycle,transition_ofCycle,transition_ofCycle,multiply_ofCycle]
  exact congrArg (ofCycle U _ _ _) (Subtype.ext (LinearMap.ext fun _ => rfl))

theorem inclusion_mul (a : U.space i) (e : i+j = p) (x : Piece U m n j) :
    inclusion U m n p (multiply m n a e x) = localMul n a e (inclusion U m n j x) := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rw [multiply_ofCycle,inclusion_ofCycle,inclusion_ofCycle,localMul_cls]
  exact congrArg (cls U _ _) (Subtype.ext rfl)

end
end CharTwo.Canonical.Direct
