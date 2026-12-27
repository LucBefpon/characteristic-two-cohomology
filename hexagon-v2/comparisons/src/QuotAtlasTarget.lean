import QuotAtlasField

/-! A given immersion on a principal basis determines the identification
on sections and the target patch. No coordinates on the entire open are
among the inputs. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K R E Y ι : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    [TopologicalSpace Y] {O : Opens Y} {U : Set R} {P : GivenSheaf K E Y}
    {w : O ≃ₜ zariski U} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T)

section
variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    (o : Identification P.stalks (Base.rings K R E) O)
    (hw : Set.range o.pt = (zariski U : Set (PrimeSpectrum R)))

def targetSections : global (represented K U) ≃ₐ[K] P.obj O :=
  let h₁ : o.image (show O ≤ O from le_rfl) ≤ zariski U := by
    rintro _ ⟨x,_,rfl⟩
    exact hw.subset ⟨x,rfl⟩
  let h₂ : zariski U ≤ o.image (show O ≤ O from le_rfl) := by
    intro p hp
    obtain ⟨x,rfl⟩ := hw.symm.subset hp
    exact ⟨x,x.property,rfl⟩
  (((Sections.comparison E U).trans (sameSections _ h₁ h₂)).trans
    (o.pull le_rfl)).trans (a.equiv O).symm

def rebuild : P.Patch R O where
  pt := o.pt
  emb := o.emb
  coord := (a.equiv O).symm.toAlgHom.comp (baseOn o.regular le_rfl)
  value h r := by
    obtain ⟨x,hx⟩ := h
    exact congrArg (fun s : Sec P.stalks O => s.val ⟨x,hx⟩)
      ((a.equiv O).apply_symm_apply (baseOn o.regular le_rfl r))
  principal b hb := by
    let i := overBasic_le o.emb b
    let V := overBasic o.emb b
    let m := (a.equiv O).symm.toAlgHom.comp (baseOn o.regular le_rfl)
    let := ((P.res i).comp m).toRingHom.toAlgebra
    let := (baseOn o.regular i).toRingHom.toAlgebra
    let : IsLocalization.Away b (Sec P.stalks V) := o.orbitOpen.principal b hb
    have h (r : R) : a.equiv V ((P.res i) (m r)) = baseOn o.regular i r := by
      rw [a.natural]
      exact congrArg (restrict i) ((a.equiv O).apply_symm_apply (baseOn o.regular le_rfl r))
    let e : P.obj V ≃ₐ[R] Sec P.stalks V :=
      AlgEquiv.ofRingEquiv (f := (a.equiv V).toRingEquiv) h
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers b) e.symm

theorem target_coord (r : R) :
    targetSections a o hw (restrictGlobal K U r) = (rebuild a o).coord r := rfl

include hw in
theorem target_bijective (hb : Function.Bijective (restrictGlobal K U)) :
    Function.Bijective (rebuild a o).coord :=
  (targetSections a o hw).bijective.comp hb

end

namespace PieceMaps

variable [PreirreducibleSpace Y] [IsDomain R] (c : PieceMaps P w)
    (hu : (zariski U : Set (PrimeSpectrum R)).Nonempty)

def targetPatch (a : P.Cover T) :
    letI := (c.scalar hu).toRingHom.toAlgebra
    P.Patch R O :=
  letI := (c.scalar hu).toRingHom.toAlgebra
  letI := c.tower hu
  letI := c.fraction a hu
  rebuild a (c.identify hu a)

theorem target_point (x : O) :
    letI := (c.scalar hu).toRingHom.toAlgebra
    (c.targetPatch hu a).pt x = primeAt w x := rfl

theorem target_piece (i : U × R) (r : R) :
    letI := (c.scalar hu).toRingHom.toAlgebra
    P.res (piece_le w i) ((c.targetPatch hu a).coord r) = c.map i r := by
  let := (c.scalar hu).toRingHom.toAlgebra
  let p := c.targetPatch hu a
  apply (a.equiv (piece w i)).injective
  apply sec_ext
  intro x
  have h : (piece w i : Set Y).Nonempty := ⟨x.val,x.property⟩
  exact (P.compat (piece_le w i) h (p.coord r)).trans
    ((p.value _ r).trans (c.value hu i h r).symm)

theorem unique_glue (r : R) :
    letI := (c.scalar hu).toRingHom.toAlgebra
    let p := c.targetPatch hu a
    ∀ s : P.obj O, (∀ i, P.res (piece_le w i) s = c.map i r) → s = p.coord r := by
  let := (c.scalar hu).toRingHom.toAlgebra
  intro p s hs
  apply P.local_ext (piece w) (piece_le w)
  · intro x
    obtain ⟨i,hi,_⟩ := piece_basis w x x.property
    exact ⟨i,hi⟩
  intro i
  exact (hs i).trans (c.target_piece a hu i r).symm

#print axioms targetSections
#print axioms target_bijective
#print axioms target_piece
#print axioms unique_glue

end PieceMaps
end
end QuotAtlas
