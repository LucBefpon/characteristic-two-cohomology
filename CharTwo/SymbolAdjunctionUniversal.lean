import CharTwo.SymbolAdjunctionNatural

/-!
# The character induction functor without hypotheses on the subgroup

Take the subspace of ambient functions satisfying the transformation
law over all commutative algebras. Its stability is checked over the
tensor product with the ambient coordinate ring, so the induced
coaction and adjunction are available even over a finite field or
for a nonreduced subgroup.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Representation Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {D : AffineGroup K B}

namespace Hom
variable (j : D.Hom G) (χ : D.NaturalCharacter)

def sections : Submodule K A where
  carrier := {a | ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (b : D.Point S),
    (g * (j.point b)⁻¹).eval a = (χ.hom S b : S) * g.eval a}
  zero_mem' := fun _ _ _ _ _ => by rw [map_zero,map_zero,mul_zero]
  add_mem' ha hb := fun S _ _ g b => by rw [map_add,map_add,ha S,hb S,mul_add]
  smul_mem' c x hx := fun S _ _ g b => by rw [map_smul,map_smul,hx S,mul_smul_comm]

theorem slice_left (u : G.Dual) (s : S) (x : S ⊗[K] A) :
    Bar.FiniteGroup.slice u.lin ((includeLeft : S →ₐ[K] S ⊗[K] A) s * x) = s * Bar.FiniteGroup.slice u.lin x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [mul_add,map_add,hx,hy]
  | tmul t a =>
    change Bar.FiniteGroup.slice u.lin ((s ⊗ₜ[K] (1 : A)) * (t ⊗ₜ[K] a)) = _
    rw [tmul_mul_tmul,one_mul,Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple,
      mul_smul_comm]

theorem left_generic (u : G.Dual) (a : A) (g : G.Point S) :
    g.eval (G.leftRegular.rep.action u a) =
      Bar.FiniteGroup.slice u.lin (((G.input S)⁻¹ * Point.extend includeLeft g).eval a) := by
  rw [←G.leftRegular_point,AlgebraAction.point_def]
  change g.eval (Bar.FiniteGroup.slice u.lin (G.leftRegularMap a)) =
    Bar.FiniteGroup.slice u.lin (productMap (includeLeft.comp g.eval) includeRight (G.leftRegularMap a))
  generalize G.leftRegularMap a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [Bar.FiniteGroup.slice_simple,map_smul,productMap_apply_tmul]
    change _ = Bar.FiniteGroup.slice u.lin ((g.eval x ⊗ₜ[K] (1 : A)) * ((1 : S) ⊗ₜ[K] y))
    rw [tmul_mul_tmul,mul_one,one_mul,Bar.FiniteGroup.slice_simple]

theorem sections_stable (u : G.Dual) {a : A} (ha : a ∈ j.sections χ) :
    G.leftRegular.rep.action u a ∈ j.sections χ := by
  intro S _ _ g b
  let e : S →ₐ[K] S ⊗[K] A := includeLeft
  have hm : Point.extend e (j.point b) = j.point (Point.extend e b) := rfl
  have hc : (χ.hom _ (Point.extend e b) : S ⊗[K] A) = e (χ.hom S b : S) :=
    congrArg Units.val (χ.natural e b)
  rw [left_generic,left_generic,map_mul,map_inv,←mul_assoc,hm,
    ha _ _ (Point.extend e b),hc]
  exact slice_left u _ _

theorem induced_exists : ∃ X : G.Representation (j.sections χ),
    X.Intertwines G.leftRegular.rep (j.sections χ).subtype := by
  apply Representation.induce G.leftRegular.rep _ (Submodule.subtype_injective _)
  intro u x
  exact ⟨⟨_,j.sections_stable χ u x.property⟩,rfl⟩

def inductionRep : G.Representation (j.sections χ) := (j.induced_exists χ).choose

def canonicalSections : SectionModel j χ (j.inductionRep χ) where
  coordinate := ⟨(j.sections χ).subtype,(j.induced_exists χ).choose_spec⟩
  injective := Submodule.subtype_injective _
  sections a := by
    change a ∈ (j.sections χ).subtype.range ↔ a ∈ j.sections χ
    rw [Submodule.range_subtype]

variable {M : Type} [AddCommGroup M] [Module K M]

def inductionAdjunction (V : G.Representation M) :
    V.homSpace (j.inductionRep χ) ≃ₗ[K] (V.pullAlong j).homSpace χ.line :=
  (j.canonicalSections χ).reciprocity V

theorem canonical_unique {W : G.Representation M} (X : SectionModel j χ W) :
    ∃! e : M ≃ₗ[K] (j.sections χ), W.Intertwines (j.inductionRep χ) e.toLinearMap ∧
      ∀ x, (e x).val = X.coordinate.val x :=
  X.unique (j.canonicalSections χ)

end Hom
end
end CharTwo.AffineGroup
