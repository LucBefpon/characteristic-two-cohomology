import Char2AtlasSheafEquiv
import Char2AtlasReducedGerms

/-!
Reverse comparison. Every concrete covered space supplies the independent
sheaf data, and the construction recovers its given point rings.
-/
namespace Char2Atlas.GivenSheaf
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Y ι R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [PreirreducibleSpace Y] {L : Y → Subalgebra K E} {O U : Opens Y}
    {T : ι → Subalgebra K E} {B : Subalgebra K E}

/-- Generic value with no choice on the empty open. -/
def generic (L : Y → Subalgebra K E) (h : (U : Set Y).Nonempty) : Sec L U →ₐ[K] E where
  toFun s := s.val ⟨h.choose, h.choose_spec⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def concrete (L : Y → Subalgebra K E) : GivenSheaf K E Y where
  obj := Sec L
  ring _ := inferInstance
  alg _ := inferInstance
  res i := restrict i
  id _ := restrict_id
  comp i j := restrict_comp i j
  glue W i h := sheaf W i h
  gen h := generic L h
  compat _ _ s := constant_field s _ _

theorem recover (rep : Representatives L) : (concrete L).stalks = L := by
  funext y
  ext z
  constructor
  · rintro ⟨W, hw, s, rfl⟩
    let t : Sec L W := s
    have h : (W : Set Y).Nonempty := ⟨y, hw⟩
    change t.val ⟨h.choose, h.choose_spec⟩ ∈ L y
    rw [constant_field t _ ⟨y, hw⟩]
    exact sec_mem t ⟨y, hw⟩
  · intro hz
    obtain ⟨W, hw, s, he⟩ := rep y ⟨z, hz⟩
    have h : (W : Set Y).Nonempty := ⟨y, hw⟩
    exact ⟨W, hw, s, (constant_field s ⟨h.choose, h.choose_spec⟩ ⟨y, hw⟩).trans
      (congrArg Subtype.val he)⟩

def of_identification [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E] (o : Identification L (Base.rings K R E) O) :
    (concrete L).Patch R O where
  pt := o.pt
  emb := o.emb
  coord := baseOn o.regular le_rfl
  value _ _ := rfl
  principal b hb := o.orbitOpen.principal b hb

omit [PreirreducibleSpace Y] in
def affineId [IsFractionRing B E] (c : Affine L B) :
    Identification L (Base.rings K B E) c.domain where
  pt := c.emb.isEmbedding.toHomeomorph.symm
  emb := c.emb.isEmbedding.toHomeomorph.symm.isOpenEmbedding
  rings x := by
    let e : PrimeSpectrum B ≃ₜ c.domain := c.emb.isEmbedding.toHomeomorph
    obtain ⟨p, rfl⟩ := e.surjective x
    change L (c.pt p) = Base.rings K B E (e.symm (e p))
    rw [e.symm_apply_apply]
    ext z
    rw [c.localRing, Base.mem_iff]
    rfl

def of_charts [∀ i, IsFractionRing (T i) E] (c : ∀ i, Affine L (T i))
    (cover : ∀ y, ∃ i, y ∈ (c i).domain) : (concrete L).Cover T where
  dom i := (c i).domain
  patch i := of_identification (affineId (c i))
  onto i := (c i).emb.isEmbedding.toHomeomorph.symm.surjective
  covers := cover

end
end Char2Atlas.GivenSheaf
