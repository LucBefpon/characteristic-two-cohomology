import CharTwo.VertexSymmetricAdic

/-!
# Literal linear subquotients of a multiplicative filtration

For an ideal filtration `W`, pass from the Rees presentation of the
associated graded to the ordinary module quotient `W q / W (q+1)`.
This applies to the identity ideal and to the filtration on Tate classes.
-/

namespace CharTwo.Symbol
noncomputable section
set_option autoImplicit false

variable (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    (W : ℕ → Ideal A) (q : ℕ)

/-- The q-th level regarded as a vector subspace. -/
abbrev levelSpace : Submodule K A := (W q).restrictScalars K

/-- The next level, inside the current level. -/
def nextSpace : Submodule K (levelSpace K W q) :=
  (levelSpace K W (q+1)).comap (levelSpace K W q).subtype

theorem mem_nextSpace (a : levelSpace K W q) :
    a ∈ nextSpace K W q ↔ a.val ∈ W (q+1) := Iff.rfl

/-- The actual vector space quotient of consecutive filtration levels. -/
abbrev layerQuotient := ↥(levelSpace K W q) ⧸ nextSpace K W q

def layerClass (a : A) (ha : a ∈ W q) : layerQuotient K W q :=
  Submodule.Quotient.mk (⟨a,ha⟩ : levelSpace K W q)

theorem layerClass_surjective (x : layerQuotient K W q) :
    ∃ a ha, layerClass K W q a ha = x := by
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective (nextSpace K W q) x
  exact ⟨a.val,a.property,rfl⟩

variable [Filtration W]

/-- The linear term map before dividing out the next filtration level. -/
def levelTerm : levelSpace K W q →ₗ[K] grade K W q :=
  (initialLinear (W := W) (levelSpace K W q).subtype q
    (fun a => a.property)).codRestrict _ (fun a => (mem_grade K W).mpr ⟨a.val,a.property,rfl⟩)

theorem levelTerm_val (x : levelSpace K W q) :
    (levelTerm K W q x).val = term W q x.val x.property := rfl

theorem levelTerm_ker : LinearMap.ker (levelTerm K W q) = nextSpace K W q := by
  ext x
  rw [LinearMap.mem_ker, mem_nextSpace, Subtype.ext_iff, levelTerm_val]
  exact term_eq_zero_iff _ _

theorem levelTerm_surjective : Function.Surjective (levelTerm K W q) := by
  intro x
  obtain ⟨a,ha,h⟩ := (mem_grade K W).mp x.property
  exact ⟨⟨a,ha⟩,Subtype.ext h⟩

/-- No choice of representative enters this equivalence. -/
def layerEquiv : layerQuotient K W q ≃ₗ[K] grade K W q :=
  (Submodule.quotEquivOfEq _ _ (levelTerm_ker K W q).symm).trans
    ((levelTerm K W q).quotKerEquivOfSurjective (levelTerm_surjective K W q))

theorem layerEquiv_class (a : A) (ha : a ∈ W q) :
    (layerEquiv K W q (layerClass K W q a ha)).val = term W q a ha := by
  rw [layerEquiv, layerClass, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

variable {K W q} {R : Type} [CommRing R] [Algebra K R]
    (e : Gr W ≃ₐ[K] R) (P : Submodule K R) (h : ∀ x, e x ∈ P ↔ x ∈ grade K W q)

include h in
theorem gradedEquiv_image :
    (grade K W q).map e.toLinearEquiv.toLinearMap = P := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [h]
  constructor
  · rintro ⟨z,hz,hzx⟩
    exact e.injective hzx ▸ hz
  · exact fun hx => ⟨x,hx,rfl⟩

def layerIso : layerQuotient K W q ≃ₗ[K] P :=
  (layerEquiv K W q).trans
    (e.toLinearEquiv.ofSubmodules _ _ (gradedEquiv_image e P h))

theorem layerIso_class (a : A) (ha : a ∈ W q) :
    (layerIso e P h (layerClass K W q a ha)).val = e (term W q a ha) := by
  rw [layerIso, LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply, layerEquiv_class]
  rfl

end
end CharTwo.Symbol
