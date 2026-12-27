import CharTwo.SymbolPGLBasis
import CharTwo.SymbolPGLFraction

/-!
# Field degree of the image over relative squares

The two fields are the fraction fields of the subalgebras of K[u,v].
Their structure map is induced by the actual inclusion. The extension
has exponent one and the image of uv generates it.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
variable (K : Type) [Field K] [CharP K 2]

abbrev squareField := FractionRing (PSq K)
abbrev imageField := FractionRing (E K)

def fieldMap : squareField K →+* imageField K :=
  IsFractionRing.lift (g := (algebraMap (E K) (imageField K)).comp (embedSquares K).toRingHom)
    ((IsFractionRing.injective (E K) (imageField K)).comp (embedSquares_injective K))

abbrev fieldExtension : Algebra (squareField K) (imageField K) := (fieldMap K).toAlgebra

attribute [local instance] fieldExtension

theorem fieldMap_apply (a : PSq K) :
    algebraMap (squareField K) (imageField K) (algebraMap (PSq K) (squareField K) a) =
      algebraMap (E K) (imageField K) (embedSquares K a) := by
  change fieldMap K (algebraMap (PSq K) (squareField K) a) = _
  rw [fieldMap,IsFractionRing.lift_algebraMap]
  rfl

def fieldMixed := algebraMap (E K) (imageField K) (mixed K)

theorem field_square (x : imageField K) :
    ∃ a : squareField K, algebraMap (squareField K) (imageField K) a = x^2 :=
  Fraction.square (embedSquares K).toRingHom (fieldMap_apply K) (embed_square K) x

theorem field_span (x : imageField K) :
    ∃ a b : squareField K, algebraMap (squareField K) (imageField K) a +
      algebraMap (squareField K) (imageField K) b * fieldMixed K = x :=
  Fraction.span (embedSquares K).toRingHom (fieldMap_apply K) (embed_square K)
    (mixed K) (normal_form K) x

theorem field_independent (a : squareField K) :
    algebraMap (squareField K) (imageField K) a ≠ fieldMixed K :=
  Fraction.independent (embedSquares K).toRingHom (fieldMap_apply K)
    (mixed K) (independent K) a

theorem field_degree_two : Module.finrank (squareField K) (imageField K) = 2 :=
  Fraction.finrank (fieldMixed K) (field_independent K) (field_span K)

theorem field_adjoin :
    Algebra.adjoin (squareField K) ({fieldMixed K} : Set (imageField K)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,b,rfl⟩ := field_span K x
  exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl))

end
end CharTwo.PGL2
