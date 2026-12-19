import CharTwo.SymbolAdjunctionSections

/-!
# Naturality in the inducing character and uniqueness of induction

A rational map between two character lines induces the corresponding
map of sections. This gives the second naturality square, and identifies
any two realizations by a unique rational isomorphism over the sections.
-/
namespace CharTwo.AffineGroup.SectionModel
open Representation
noncomputable section
set_option autoImplicit false
variable {K A B M N P Q : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    [AddCommGroup Q] [Module K Q] {G : AffineGroup K A} {D : AffineGroup K B}
    {j : D.Hom G} {χ ψ θ : D.NaturalCharacter} {V : G.Representation M}
    {W : G.Representation N} {U : G.Representation P} {T : G.Representation Q}
    (X : SectionModel j χ W) (Y : SectionModel j ψ U) (Z : SectionModel j θ T)

def map (c : χ.line.homSpace ψ.line) : W.homSpace U :=
  (Y.reciprocity W).symm (HomSpace.comp c X.atOne)

theorem reciprocity_map (c : χ.line.homSpace ψ.line) :
    Y.reciprocity W (X.map Y c) = HomSpace.comp c X.atOne :=
  (Y.reciprocity W).apply_symm_apply _

theorem natural_target (c : χ.line.homSpace ψ.line) (p : V.homSpace W) :
    Y.reciprocity V (HomSpace.comp (X.map Y c) p) =
      HomSpace.comp c (X.reciprocity V p) := by
  rw [Y.natural,X.reciprocity_map]
  rfl

theorem map_coordinate (c : χ.line.homSpace ψ.line) (x : N) :
    Y.coordinate.val ((X.map Y c).val x) = c.val 1 • X.coordinate.val x := by
  have he : HomSpace.comp Y.coordinate (X.map Y c) = c.val 1 • X.coordinate := by
    apply W.regularEquiv.injective
    rw [map_smul]
    refine (congrArg Subtype.val (X.reciprocity_map Y c)).trans ?_
    apply LinearMap.ext
    intro m
    change c.val (X.atOne.val m) = c.val 1 * X.atOne.val m
    rw [mul_comm,←smul_eq_mul,←map_smul,smul_eq_mul,mul_one]
  exact LinearMap.congr_fun (congrArg Subtype.val he) x

theorem map_identity : X.map X (HomSpace.id χ.line) = HomSpace.id W := by
  apply (X.reciprocity W).injective
  rw [X.reciprocity_map]
  rfl

theorem map_comp (f : χ.line.homSpace ψ.line) (g : ψ.line.homSpace θ.line) :
    X.map Z (HomSpace.comp g f) = HomSpace.comp (Y.map Z g) (X.map Y f) := by
  apply (Z.reciprocity W).injective
  rw [Y.natural_target,X.reciprocity_map,X.reciprocity_map]
  rfl

variable (Y' : SectionModel j χ U)

def equiv : N ≃ₗ[K] P :=
  LinearEquiv.ofLinearMap (X.map Y' (HomSpace.id χ.line)).val (Y'.map X (HomSpace.id χ.line)).val
    (congrArg Subtype.val ((Y'.map_comp X Y' (HomSpace.id χ.line) (HomSpace.id χ.line)).symm.trans
      Y'.map_identity))
    (congrArg Subtype.val ((X.map_comp Y' X (HomSpace.id χ.line) (HomSpace.id χ.line)).symm.trans
      X.map_identity))

theorem equiv_rational : W.Intertwines U (X.equiv Y').toLinearMap :=
  (X.map Y' (HomSpace.id χ.line)).property

theorem equiv_coordinate (x : N) : Y'.coordinate.val (X.equiv Y' x) = X.coordinate.val x :=
  (X.map_coordinate Y' (HomSpace.id χ.line) x).trans (one_smul K _)

theorem unique : ∃! e : N ≃ₗ[K] P,
    W.Intertwines U e.toLinearMap ∧ ∀ x, Y'.coordinate.val (e x) = X.coordinate.val x := by
  refine ⟨X.equiv Y',⟨X.equiv_rational Y',X.equiv_coordinate Y'⟩,fun e he => ?_⟩
  exact LinearEquiv.ext fun x => Y'.injective ((he.2 x).trans (X.equiv_coordinate Y' x).symm)

end
end CharTwo.AffineGroup.SectionModel
