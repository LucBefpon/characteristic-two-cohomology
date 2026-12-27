import PhaseTwo.ManuscriptSteinbergBigCell
import CharTwo.LocalTorusDiagonal
import CharTwo.VertexFixedVectors

/-! # Finite-dimensional modules of translates with a torus weight basis -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol
namespace BigCell

def cyclic (G : AffineGroup K A) (x : A) : Submodule K A :=
  Submodule.span K (Set.range (fun g => G.regularR g x))

theorem self_mem (x : A) : x ∈ cyclic G x := by
  refine Submodule.subset_span ⟨1,?_⟩
  change G.regularR 1 x = x
  rw [map_one]
  rfl

theorem cyclic_stable (x : A) : Weights.Stable G.rightRegular.rep.onPoints (cyclic G x) := by
  rw [G.rightRegular_points]
  intro g y hy
  change G.regularR g y ∈ cyclic G x
  refine Submodule.span_induction (p := fun z _ => G.regularR g z ∈ cyclic G x) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨u,rfl⟩
    exact Submodule.subset_span ⟨g*u,by simp only [map_mul,mul_apply_eq_comp]⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem finite (sep : G.separating) (x : A) : Module.Finite K (cyclic G x) := by
  obtain ⟨W,hx,hf,Y,hY⟩ := G.rightRegular.rep.finite_subrepresentation x
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  have h := (Representation.intertwines_points sep _ _ _).mp hY g ⟨x,hx⟩
  rw [G.rightRegular_points] at h
  change G.regularR g (W.subtype ⟨x,hx⟩) ∈ W
  rw [h]
  exact (Y.onPoints g ⟨x,hx⟩).property

/-- The chosen top has maximal height. No simplicity is asserted yet. -/
theorem translated [Infinite K] (sep : G.separating) (d : F.Data)
    {x : A} (hx : x ≠ 0) :
    ∃ (V : Highest F) (e : V.V →ₗ[K] A), Function.Injective e ∧
      (∀ y, e y ∈ cyclic G x) ∧ x ∈ e.range ∧
      (∀ g y, G.regularR g (e y) = e (V.ρ.onPoints g y)) ∧
      ∀ i, d.height (V.wt i) ≤ d.height (V.wt V.top) := by
  let W := cyclic G x
  let := finite sep x
  let : Nontrivial W := ⟨⟨x,self_mem _⟩,0,fun h => hx (congrArg Subtype.val h)⟩
  obtain ⟨ρ,hρ⟩ := G.rightRegular.rep.induce W.subtype W.subtype_injective (by
    intro u y
    rw [Submodule.range_subtype]
    exact Representation.stable_of_points sep _ _ (cyclic_stable x) y.property u)
  have h : RegularCoefficients ρ.onPoints :=
    fun f y => ⟨_,ρ.regular_coeff f y⟩
  obtain ⟨b,w,hw⟩ := F.T.weight_basis h (Module.finBasis K W)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => d.height (w i))
    ⟨⟨0,Module.finrank_pos⟩,Finset.mem_univ _⟩
  have hm := (Representation.intertwines_points sep _ _ _).mp hρ
  rw [G.rightRegular_points] at hm
  exact ⟨⟨W,ρ,_,b,w,fun t i => hw i t,j⟩,W.subtype,W.subtype_injective,
    fun y => y.property,⟨⟨x,self_mem _⟩,rfl⟩,hm,fun i => hj i (Finset.mem_univ i)⟩


end BigCell

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
