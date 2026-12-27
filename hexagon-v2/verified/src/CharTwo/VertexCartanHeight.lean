import CharTwo.VertexCartanCharacter
import CharTwo.VertexHeightDimension
import CharTwo.VertexHeightGorenstein

/-!
# Dimension and self-injective dimension for the two untwists

The height argument works for either action without an internal grading.
Finiteness of the zero section and the cascade expansion suffice for
connectedness of both Cartan gradings.
-/

noncomputable section
namespace CharTwo

set_option autoImplicit false

namespace Vertex.Free

variable {K C : Type} [Field K] [IsAlgClosed K] [CommRing C] [IsDomain C] [Algebra K C]
    {H : ℤ → C → Prop} (L : Regular.Grading (algebraMap K C) H)

theorem connected_of_finite (h : Module.Finite K (L.part 0)) : Connected K H := by
  let B : Subalgebra K C := {
    carrier := L.part 0
    add_mem' := fun hx hy => (L.part 0).add_mem hx hy
    zero_mem' := (L.part 0).zero_mem
    mul_mem' := by
      intro a b ha hb
      change H 0 (a*b)
      simpa only [zero_add] using L.multiply (show H 0 a from ha) (show H 0 b from hb)
    one_mem' := by
      change H 0 1
      simpa only [map_one] using L.scalar 1
    algebraMap_mem' := L.scalar }
  let : Module.Finite K B := h
  let := Algebra.IsIntegral.of_finite K B
  intro x hx
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).surjective
    (⟨x,hx⟩ : B)
  exact ⟨c,congrArg (fun z : B => z.val) hc⟩

end Vertex.Free

namespace AffineGroup.Flag.Data

open Vertex
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}

section
variable [Infinite K]

def HeightIso.comparison (e : d.HeightIso X) :
    Transfer.Height K (d.heightFiltration X) d.heightPart where
  equiv := e.equiv.symm
  bottom := e.bottom
  grade q z := by
    rw [← e.height,e.equiv.apply_symm_apply]

theorem HeightIso.gorenstein_of_presentation [IsDomain d.Cartan] (e : d.HeightIso X)
    {σ B : Type} [Fintype σ] [Fintype B] {n : ℕ} {w : B → ℕ}
    {r : σ → d.Cartan} {g : B → d.Cartan}
    (P : Free.Presentation K d.heightPart n w r g) (hw : Free.Symmetric w) :
    Gorenstein R :=
  e.comparison.gorenstein_of_presentation d.cartanHeightGrading P hw

end

variable [IsAlgClosed K]

theorem cartan_connected_of_zero [IsDomain d.Cartan]
    (f : F.P → ℤ) (L : Regular.Grading (algebraMap K d.Cartan)
      (fun q x => x ∈ d.cartanPiece f q))
    (h : ∀ i : d.Λ, f i.val = 0 → i = 0)
    (hf : Module.Finite K (d.nabla 0)) :
    Free.Connected K (fun q x => x ∈ d.cartanPiece f q) := by
  apply Free.connected_of_finite L
  let p : L.part 0 →ₗ[K] d.nabla 0 :=
    (d.cartanFamily.component 0).comp (L.part 0).subtype
  apply Module.Finite.of_injective p
  intro x y he
  apply Subtype.ext
  apply Indexed.ext
  intro i
  by_cases h0 : f i.val = 0
  · rw [h i h0]
    exact congrArg (fun z : d.nabla 0 => z.val) he
  exact (x.property i h0).trans (y.property i h0).symm

theorem Expansion.height_connected [IsDomain d.Cartan] (h : d.Expansion)
    (hf : Module.Finite K (d.nabla 0)) : Free.Connected K d.heightPart :=
  cartan_connected_of_zero d.height d.cartanHeightGrading
    (fun _ => h.height_eq_zero.mp) hf

theorem Expansion.degree_connected [IsDomain d.Cartan] (h : d.Expansion)
    (hf : Module.Finite K (d.nabla 0)) : Free.Connected K d.degreePart :=
  cartan_connected_of_zero d.degree d.cartanDegreeGrading
    (fun _ => h.degree_eq_zero.mp) hf

variable [Algebra.FiniteType K d.Cartan]

theorem HeightIso.dimension [IsDomain d.Cartan] (e : d.HeightIso X) (h : d.Expansion)
    (hf : Module.Finite K (d.nabla 0)) : ringKrullDim R = ringKrullDim d.Cartan :=
  e.comparison.dimension d.cartanHeightGrading (h.height_connected hf)

theorem HeightIso.gorenstein [IsDomain d.Cartan] (e : d.HeightIso X) (h : d.Expansion)
    (hf : Module.Finite K (d.nabla 0)) (hs : Free.BoundedPairing K d.heightPart) :
    Gorenstein R :=
  e.comparison.gorenstein d.cartanHeightGrading (h.height_connected hf) hs

namespace CohomologicalComparison
variable [CharP K 2] [Algebra.FiniteType K A] {s : G.Smooth} (hc : d.CohomologicalComparison s)

include hc in
theorem dimensions (h : G.Reductive) (hex : d.Expansion) (et : d.HeightIso (G.tateUntwist s)) :
    ringKrullDim G.H = ringKrullDim d.Cartan ∧ ringKrullDim G.T = ringKrullDim d.Cartan := by
  let := d.cartan_domain h
  have hf : Module.Finite K (d.nabla 0) := hc.finite_sections 0
  obtain ⟨e,_⟩ := hc
  exact ⟨e.dimension hex hf,et.dimension hex hf⟩

include hc in
theorem both_gorenstein (h : G.Reductive) (hex : d.Expansion)
    (et : d.HeightIso (G.tateUntwist s)) (hp : Free.BoundedPairing K d.heightPart) :
    Gorenstein G.H ∧ Gorenstein G.T := by
  let := d.cartan_domain h
  have hf : Module.Finite K (d.nabla 0) := hc.finite_sections 0
  obtain ⟨e,_⟩ := hc
  exact ⟨gorenstein_equiv (Untwist.of K G.H) (e.gorenstein hex hf hp),
    gorenstein_equiv (Untwist.of K G.T) (et.gorenstein hex hf hp)⟩

end CohomologicalComparison
end AffineGroup.Flag.Data
end CharTwo
