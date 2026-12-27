import FrobBridgeCanonical
import FrobBridgePresentation
import Char2AtlasSheafCanonical

/-! The same point action and canonical condition on the supplied sheaf.
The comparisons use the actual inverse pullback on each translated open. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas Space
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false

variable {K E A R Y ι : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {B : G.Flag} {d : B.Data}
    [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {X : G.AlgebraAction R} {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T) [∀ y, IsLocalRing (P.stalks y)]
    (α : Action X P.stalks)

def givenTranslation (g : G.Point K) : supplied a ≅ supplied a :=
  (presentation a).symm ≪≫ translation α (representatives a.charts a.cover) g ≪≫ presentation a

theorem givenTranslation_app (g : G.Point K) (U : Opens Y) (s : P.obj U) :
    (givenTranslation a α g).hom.app U s =
      a.pullTo α g (V := α.pre g U) (fun _ h => h) s := rfl

omit [CharP K 2] [∀ y, IsLocalRing (P.stalks y)] in
theorem conjugate_realize (g : G.Point K) (ψ : P.FMap) (U : Opens Y) (s : P.obj U) :
    a.equiv U (a.conjugateAt α g ψ U s) =
      α.conjugateAt g (a.realize ψ) U (a.equiv U s) := by
  unfold GivenSheaf.Cover.conjugateAt
  erw [a.pullTo_apply, ← a.realize_apply, a.pullTo_apply]
  rfl

theorem given_translate_iff (g : G.Point K) (σ τ : P.FMap) :
    Along (givenTranslation a α g).hom (givenEquiv a τ) (givenEquiv a σ) ↔
      ∀ U (s : P.obj U), a.conjugateAt α g σ U s = τ.app U s := by
  let r := representatives a.charts a.cover
  have he : Along (givenTranslation a α g).hom (givenEquiv a τ) (givenEquiv a σ) ↔
      Along (translation α r g).hom (operatorEquiv r (a.realize τ))
        (operatorEquiv r (a.realize σ)) := by
    have hinv (v : P.FMap) : Along (presentation a).inv (givenEquiv a v)
        (operatorEquiv r (a.realize v)) := by
      apply Along.cancel (presentation_lifts a) _ (presentation_along a v)
      rw [Iso.inv_hom_id]
      exact (along_iff _ _ _).mpr fun _ _ => rfl
    constructor
    · intro h
      have hc := ((presentation_along a τ).comp h).comp (hinv σ)
      simp only [givenTranslation,Iso.trans_hom,Iso.symm_hom,Category.assoc,
        Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id] at hc
      exact hc
    · intro h
      exact (hinv τ).comp (h.comp (presentation_along a σ))
  rw [he,translate_iff]
  constructor
  · intro h U s
    apply (a.equiv U).injective
    rw [conjugate_realize,h,a.realize_apply]
  · intro h U t
    obtain ⟨s,rfl⟩ := (a.equiv U).surjective t
    rw [←conjugate_realize,h,a.realize_apply]

omit [∀ y, IsLocalRing (P.stalks y)] in
theorem given_pencil (σ τ : P.FMap) (t : K) (U : Opens Y) (s : P.obj U) :
    sectionsOf (pencil (givenEquiv a σ) (givenEquiv a τ) (algebraMap K (P.obj ⊤) t)) U s =
      σ.app U s + τ.app U (t • s) := by
  change σ.app U s + τ.app U (P.res (show U ≤ ⊤ from le_top) (algebraMap K (P.obj ⊤) t) * s) = _
  rw [AlgHom.commutes,Algebra.smul_def]

theorem given_canonical_iff (σ : P.FMap) :
    Canonical d (givenTranslation a α) (algebraMap K (P.obj ⊤)) (givenEquiv a σ) ↔
    a.Canonical α d σ := by
  constructor
  · intro h
    refine ⟨(retract_iff_one _).mp h.retract,
      fun t => (given_translate_iff a α _ σ σ).mp (h.torus t),?_⟩
    intro b hb u
    obtain ⟨τ,ht⟩ := h.root b hb u
    let v := (givenEquiv a).symm τ
    refine ⟨v,fun t U s => ?_⟩
    let m := (givenEquiv a).symm (pencil (givenEquiv a σ) τ (algebraMap K (P.obj ⊤) t))
    exact ((given_translate_iff a α _ σ m).mp (ht t) U s).trans (given_pencil a σ v t U s)
  · intro h
    refine ⟨(retract_iff_one _).mpr h.one,
      fun t => (given_translate_iff a α _ σ σ).mpr (h.torus t),?_⟩
    intro b hb u
    obtain ⟨τ,ht⟩ := h.root b hb u
    refine ⟨givenEquiv a τ,fun t => ?_⟩
    let m := (givenEquiv a).symm (pencil (givenEquiv a σ) (givenEquiv a τ)
      (algebraMap K (P.obj ⊤) t))
    exact (given_translate_iff a α _ σ m).mpr fun U s =>
      (ht t U s).trans (given_pencil a σ τ t U s).symm

#print axioms givenTranslation_app
#print axioms conjugate_realize
#print axioms given_translate_iff
#print axioms given_pencil
#print axioms given_canonical_iff

end
end FrobBridge
