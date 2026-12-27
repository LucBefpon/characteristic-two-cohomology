import CharTwo.VertexCartanProjection
import CharTwo.VertexAssociatedSubspace

/-!
# Comparison on each simultaneous degree and weight

The inverse height isomorphism identifies the two associated gradeds.
Projecting the chosen homogeneous lifts to a fixed torus weight then
identifies the corresponding weight spaces even when the filtration
does not split as a group representation.
-/

noncomputable section
namespace CharTwo

set_option autoImplicit false

namespace Vertex.Transfer.Associated

variable {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    {J : Increasing K R} {A : Associated K J HC HR}

theorem Rep.of_degree {n q : ℤ} {x : C} {y : R} (h : A.Rep n x y)
    (L : Regular.Grading (algebraMap K R) HR) (hy : HR q y) : HC q x := by
  obtain ⟨hm,he⟩ := h
  apply (A.induced _ _).mpr
  intro m
  rw [← he]
  by_cases hn : m=n
  · subst m
    exact ⟨⟨y,hm⟩,hy,(J.component_term _ _).symm⟩
  exact ⟨0,(L.fixed_iff _ _).mp (map_zero _),(map_zero _).trans (J.component_other hn _).symm⟩

end Vertex.Transfer.Associated

namespace AffineGroup.Flag.Data.HeightIso

open Vertex
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} [Infinite K]
    {X : G.AlgebraAction R} (e : d.HeightIso X) {HR : ℤ → R → Prop}
    (L : Regular.Grading (algebraMap K R) HR)
    (E : Transfer.Associated K (d.heightFiltration X) d.degreePart HR)
    (he : E.equiv = e.equiv.symm) (q : ℤ) (μ : F.P)

include he in
theorem of_rep {n : ℤ} {x : d.Cartan} {y : R}
    (hr : E.Rep n x y) :
    ∃ hy : y ∈ d.W X.rep n, e.equiv (d.leading X n y hy) = x := by
  obtain ⟨hy,hx⟩ := hr
  rw [he] at hx
  exact ⟨hy,(e.equiv.symm_apply_eq.mp hx.symm).symm⟩

include he in
theorem joint_space
    (hs : ∀ g ∈ d.weights.torus, ∀ y ∈ L.part q, X.rep.onPoints g y ∈ L.part q) :
    E.Subspace q (d.joint q μ) (L.part q ⊓ d.weight X.rep μ) ((d.split X.rep).proj μ) where
  pure := fun _ hx => hx.1
  closed n x hx := by
    refine ⟨E.project d.cartanDegreeGrading hx.1 n,?_⟩
    have h := E.equiv_proj n x
    rw [he] at h
    rw [e.equiv.symm_apply_eq.mp h]
    apply e.component_weight
    rw [e.equiv.apply_symm_apply]
    exact hx.2
  image y hy := ⟨(d.split X.rep).proj_mem hs hy μ,(d.split X.rep).weight_proj μ y⟩
  preserve := by
    intro n x y hr hx
    obtain ⟨hy,hz⟩ := e.of_rep E he hr
    have hw : e.equiv (d.leading X n y hy) ∈ d.cartanWeight μ := hz.symm ▸ hx.2
    obtain ⟨hp,hh⟩ := e.project_symbol hy hw
    exact ⟨hp,hh.trans hr.choose_spec⟩
  source := by
    intro n x y hr hy
    refine ⟨hr.of_degree L hy.1,?_⟩
    obtain ⟨hw,hz⟩ := e.of_rep E he hr
    rw [← hz]
    exact e.leading_weight hw hy.2

def jointEquiv (e : d.HeightIso X)
    (L : Regular.Grading (algebraMap K R) HR)
    (E : Transfer.Associated K (d.heightFiltration X) d.degreePart HR)
    (he : E.equiv = e.equiv.symm) (q : ℤ) (μ : F.P)
    (hs : ∀ g ∈ d.weights.torus, ∀ y ∈ L.part q, X.rep.onPoints g y ∈ L.part q) :
    d.joint q μ ≃ₗ[K] ↥(L.part q ⊓ d.weight X.rep μ : Submodule K R) :=
  (e.joint_space L E he q μ hs).equiv d.cartanDegreeGrading L

end AffineGroup.Flag.Data.HeightIso
end CharTwo
