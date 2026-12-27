import CharTwo.TheoremB
import CharTwo.VertexAssociatedNatural
import CharTwo.VertexCartanGrading
import CharTwo.VertexCupGrading
import CharTwo.VertexGorensteinEquiv
import CharTwo.VertexSymmetry
import CharTwo.VertexGorenstein

/-!
# Consequences of the actual height comparisons for the original rings

The domain conclusion uses only the height isomorphism. For the cup
ring the cohomological comparison supplies the compatible internal
grading required in the filtered Gorenstein criterion.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open Vertex
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction B}

namespace HeightIso

variable [Infinite K] (e : d.HeightIso X) {HR : ℤ → B → Prop}

def associated (L : Regular.Grading (algebraMap K B) HR)
    (hd : ∀ (q : ℕ) z, e.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X (L.part q) z) :
    Transfer.Associated K (d.heightFiltration X) d.degreePart HR := by
  refine Transfer.Associated.of_nat e.equiv.symm e.bottom d.cartanDegreeGrading L ?_
  intro q z
  have h := hd q (e.equiv.symm z)
  rw [e.equiv.apply_symm_apply] at h
  refine h.trans ⟨?_,?_⟩
  · intro hw m
    obtain ⟨x,hx,hh,he⟩ := hw m
    exact ⟨⟨x,hx⟩,hh,he⟩
  intro hw m
  obtain ⟨x,hh,he⟩ := hw m
  exact ⟨x,x.property,hh,he⟩

include e in
theorem domain [IsDomain d.Cartan] : IsDomain B :=
  Transfer.Associated.domain e.equiv.symm e.bottom

end HeightIso

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {s : G.Smooth}

theorem tate_domain (h : G.Reductive) (e : d.HeightIso (G.tateUntwist s)) : IsDomain G.T := by
  let := d.cartan_domain h
  exact e.domain

theorem cup_domain (h : G.Reductive) (e : d.HeightIso (G.cupUntwist s)) : IsDomain G.H := by
  let := d.cartan_domain h
  exact e.domain

namespace CohomologicalComparison

variable (hc : d.CohomologicalComparison s)

include hc in
theorem associated :
    Nonempty (Transfer.Associated K (d.heightFiltration (G.cupUntwist s))
      d.degreePart G.untwistPart) := by
  obtain ⟨e,he⟩ := hc
  refine ⟨e.associated G.untwistGrading ?_⟩
  intro q z
  have h : G.untwistGrading.part q = Untwist.sub (G.Hq q) := by
    ext x
    rw [Regular.Grading.mem_part]
    change x ∈ Untwist.sub (G.cupDegree q) ↔ _
    rw [G.cupDegree_nat]
  rw [h]
  exact he q z

include hc in
theorem domain (h : G.Reductive) : IsDomain G.H := by
  obtain ⟨e,_⟩ := hc
  exact cup_domain h e

include hc in
theorem gorenstein_of_presentation (h : G.Reductive)
    {σ M : Type} [Fintype σ] [Fintype M] {n : ℕ} {w : M → ℕ}
    {r : σ → d.Cartan} {g : M → d.Cartan}
    (P : Free.Presentation K d.degreePart n w r g) (hw : Free.Symmetric w) :
    Gorenstein G.H := by
  let := d.cartan_domain h
  obtain ⟨E⟩ := hc.associated
  let T := E.split d.cartanDegreeGrading G.untwistGrading
  exact gorenstein_equiv (Untwist.of K G.H)
    (T.gorenstein d.cartanDegreeGrading G.untwistGrading P hw)

include hc in
theorem gorenstein [Algebra.FiniteType K d.Cartan] (h : G.Reductive)
    (h0 : Free.Connected K d.degreePart) (hp : Free.RegularPairing K d.degreePart) :
    Gorenstein G.H := by
  let := d.cartan_domain h
  obtain ⟨n,σ,M,hσ,hM,w,r,g,P,hw⟩ := Free.symmetric_presentation d.cartanDegreeGrading h0 hp
  exact hc.gorenstein_of_presentation h P hw

end CohomologicalComparison
end CharTwo.AffineGroup.Flag.Data
