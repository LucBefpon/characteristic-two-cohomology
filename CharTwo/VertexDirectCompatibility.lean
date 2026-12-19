import CharTwo.VertexDirectExhaustive
import CharTwo.VertexDirectMultiply

/-!
# The grading and multiplication of the ordinary Ext modules
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m k n : ℕ} {i j p : ℤ}

theorem allTransition_smul (h : m ≤ k) (a : R) (x : All U m n) :
    allTransition U h n (a • x) = a • allTransition U h n x := by
  obtain ⟨z,rfl⟩ := allClass_surjective U _ _ x
  rfl

theorem forget_multiply (a : U.space i) (e : i+j = p) (x : Piece U m n j) :
    forget U m n p (multiply m n a e x) = a.val • forget U m n j x := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rfl

theorem degree_smul {a : R} (ha : a ∈ U.space i) {x : All U m n}
    (hx : x ∈ (forget U m n j).range) : a • x ∈ (forget U m n (i+j)).range := by
  obtain ⟨y,rfl⟩ := hx
  let b : U.space i := ⟨a,ha⟩
  exact ⟨multiply m n b rfl y, forget_multiply b rfl y⟩

theorem degreeInclusion_mul (L : Internal U) (a : U.space i) (x : Degree U m n j) :
    degreeInclusion L m n (i+j) ⟨a.val • x.val,degree_smul a.property x.property⟩ =
      localMul n a rfl (degreeInclusion L m n j x) := by
  obtain ⟨y,rfl⟩ := (ordinaryEquiv L m n j).surjective x
  have he : (⟨a.val • (ordinaryEquiv L m n j y).val,degree_smul a.property
      (ordinaryEquiv L m n j y).property⟩ : Degree U m n (i+j)) =
      ordinaryEquiv L m n (i+j) (multiply m n a rfl y) :=
    Subtype.ext (forget_multiply a rfl y).symm
  rw [he,degreeInclusion_apply,degreeInclusion_apply,inclusion_mul]

end
end CharTwo.Canonical.Direct
