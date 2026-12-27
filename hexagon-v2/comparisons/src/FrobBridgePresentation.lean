import FrobBridgeDescend

/-! Transport between the two sheaves is over the identity on points.
The quotient kernels and the uniqueness assertions concern the same map
on the initially supplied sections. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas Space
noncomputable section
set_option autoImplicit false

variable {K E Q Y X ι : Type} [Field K] [CharP K 2] [Field E] [Algebra K E]
    [TopologicalSpace Y] {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T)
    [∀ y, IsLocalRing (P.stalks y)]

def presentation : atlas P.stalks (representatives a.charts a.cover) ≅ supplied a where
  hom := {
    pt := id
    cont := continuous_id
    app := fun (U : Opens Y) => (a.equiv U).toAlgHom.toRingHom
    natural i s := (a.natural i s).symm
    localOnGerms _ _ _ _ h := h }
  inv := {
    pt := id
    cont := continuous_id
    app := fun (U : Opens Y) => (a.equiv U).symm.toAlgHom.toRingHom
    natural i s := a.symm_natural i s
    localOnGerms := by
      intro U x h s hu
      change Opens Y at U
      have he := congrArg (germ P.stalks (⟨x,h⟩ : U)) ((a.equiv U).apply_symm_apply s)
      exact (congrArg IsUnit he).mp hu }
  hom_inv_id := hom_ext rfl (heq_of_eq (funext fun (U : Opens Y) =>
    RingHom.ext fun s => (a.equiv U).apply_symm_apply s))
  inv_hom_id := hom_ext rfl (heq_of_eq (funext fun (U : Opens Y) =>
    RingHom.ext fun s => (a.equiv U).symm_apply_apply s))

theorem presentation_along (ψ : P.FMap) :
    Along (presentation a).hom
      (operatorEquiv (representatives a.charts a.cover) (a.realize ψ)) (givenEquiv a ψ) :=
  (along_iff _ _ _).mpr fun _ s => (a.realize_apply ψ s).symm

theorem presentation_lifts : LocalLift (presentation a).hom := by
  intro U s x
  change Opens Y at U
  exact ⟨U,x.property,le_rfl,(a.equiv U).symm s,((a.equiv U).apply_symm_apply s).symm⟩

theorem intoSupplied_eq [Field Q] [Algebra K Q] [TopologicalSpace X]
    {M : X → Subalgebra K Q} [∀ x, IsLocalRing (M x)] (s : Representatives M)
    (f : RingedMap P.stalks M) :
    intoSupplied a s f = forgetMap (representatives a.charts a.cover) s f ≫ (presentation a).hom :=
  rfl

omit [CharP K 2] in
theorem realize_stable (ψ : P.FMap) (Z : Set Y) :
    Preserves (a.realize ψ) Z ↔ ψ.Stable Z := by
  constructor
  · intro h U t ht
    rw [a.vanishes_iff, ← a.realize_apply]
    exact h U _ ((a.vanishes_iff Z t).mp ht)
  · intro h U t ht
    obtain ⟨s,rfl⟩ := (a.equiv U).surjective t
    rw [a.realize_apply, ← a.vanishes_iff]
    exact h U s ((a.vanishes_iff Z s).mpr ht)

omit [CharP K 2] [∀ y, IsLocalRing (P.stalks y)] in
theorem realize_normal (ψ : P.FMap) (h : ∀ U, ψ.app U 1 = 1) : (a.realize ψ).Normalized := by
  intro U
  have he := a.realize_apply ψ (U := U) 1
  rw [h,map_one] at he
  exact he

variable {Z : Set Y} (hz : IsClosed Z)

def closedIn : Closed.space (representatives a.charts a.cover) hz ⟶ supplied a :=
  Closed.embed (representatives a.charts a.cover) hz ≫ (presentation a).hom

theorem closed_along (ψ : P.FMap) (τ : (Closed.space (representatives a.charts a.cover) hz).FromFrob) :
    Along (closedIn a hz) τ (givenEquiv a ψ) ↔
      Along (Closed.embed (representatives a.charts a.cover) hz) τ
        (operatorEquiv (representatives a.charts a.cover) (a.realize ψ)) :=
  ⟨fun h => Along.cancel (f := Closed.embed (representatives a.charts a.cover) hz)
      (presentation_lifts a) h (presentation_along a ψ),
    fun h => h.comp (presentation_along a ψ)⟩

theorem supplied_descends (ψ : P.FMap) :
    ψ.Stable Z ↔ ∃! τ : (Closed.space (representatives a.charts a.cover) hz).FromFrob,
      Along (closedIn a hz) τ (givenEquiv a ψ) := by
  rw [←realize_stable a, Closed.descends_iff (representatives a.charts a.cover) hz]
  exact existsUnique_congr fun τ => (closed_along a hz ψ τ).symm

#print axioms presentation
#print axioms presentation_along
#print axioms intoSupplied_eq
#print axioms realize_stable
#print axioms realize_normal
#print axioms closed_along
#print axioms supplied_descends

end
end FrobBridge
