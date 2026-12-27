import ProjBridgeFractions
import Char2AtlasSheafModel

/-! The actual projective structure sheaf of degree-zero fractions,
its generic point, affine cover, and standard overlap identities. -/
noncomputable section
namespace ProjBridge.Coordinates
open MvPolynomial Char2Atlas TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {T : ι → Subalgebra K E}
    [Nonempty ι] (p : Coordinates T)

def genericPoint : p.Model :=
  ⟨⟨Cone.prime K p.x,p.homogeneous,Classical.arbitrary ι,by
    rw [Cone.prime_mem _ (isHomogeneous_X K _),aeval_X]
    exact p.nz _⟩,le_refl p.homogeneousIdeal⟩

theorem generic_in (W : Set p.Model) (hw : IsOpen W) {q : p.Model} (hq : q ∈ W) :
    p.genericPoint ∈ W := by
  obtain ⟨_,f,_,hn,hs⟩ := p.homogeneous_neighborhood q W hw hq
  have h : p.homogeneousIdeal ≤ q.val.val.asIdeal := q.property
  exact hs _ (fun e => hn (h e))

theorem model_preirreducible : PreirreducibleSpace p.Model := by
  constructor
  rintro u v hu hv ⟨x,_,hx⟩ ⟨y,_,hy⟩
  exact ⟨p.genericPoint,trivial,p.generic_in u hu hx,p.generic_in v hv hy⟩

attribute [local instance] model_preirreducible

variable [∀ i, IsFractionRing (T i) E]

def structureSheaf := GivenSheaf.concrete p.modelRings

def modelCover : p.structureSheaf.Cover T := GivenSheaf.of_charts p.modelChart p.model_cover

theorem structure_stalks : p.structureSheaf.stalks = p.modelRings :=
  GivenSheaf.recover (representatives p.modelChart p.model_cover)

theorem structure_point (i : ι) (r : PrimeSpectrum (T i)) :
    (p.modelCover.charts i).pt r = p.fromChart i r := by
  let e : PrimeSpectrum (T i) ≃ₜ (p.modelChart i).domain :=
    (p.modelChart i).emb.isEmbedding.toHomeomorph
  let u := (p.modelCover.patch i).homeo (p.modelCover.onto i)
  have h : e.symm (u.symm r) = r := u.apply_symm_apply r
  exact congrArg Subtype.val (e.symm.injective (h.trans (e.symm_apply_apply r).symm))

theorem structure_domain (i : ι) (q : p.Model) :
    q ∈ (p.modelCover.charts i).domain ↔ X i ∉ q.val.val.asIdeal := by
  change q ∈ Set.range (p.modelCover.charts i).pt ↔ _
  rw [show (p.modelCover.charts i).pt = p.fromChart i from funext (p.structure_point i),
    p.chart_range]
  rfl

theorem model_overlaps : p.Overlaps p.modelCover := by
  intro i j
  have test (r : PrimeSpectrum (T i)) :
      (p.modelCover.charts i).pt r ∈ (p.modelCover.charts j).domain ↔
        p.ratioElem i j ∉ r.asIdeal := by
    rw [p.structure_domain,p.structure_point,p.fromChart_X]
  apply le_antisymm
  · rintro _ ⟨⟨r,rfl⟩,hr⟩
    exact (p.modelCover.charts i).mem_basic.mpr ((test r).mp hr)
  · rintro _ ⟨r,hr,rfl⟩
    exact ⟨(p.modelCover.charts i).mem_domain r,(test r).mpr hr⟩

end ProjBridge.Coordinates
end
