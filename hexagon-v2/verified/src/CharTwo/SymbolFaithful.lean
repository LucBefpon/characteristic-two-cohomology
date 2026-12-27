import CharTwo.SymbolBorelFixed
import CharTwo.VertexUnipotent

/-!
# Finite faithful regular representations of affine groups

The finite span of the translates of a set of algebra generators
carries an action separating all points. The space contains the
actual algebra generators.
-/
namespace CharTwo.AffineGroup
open Symbol Vertex
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A}

theorem Flag.RegularCoefficients.restrict {ρ : Action K (G.Point K) V}
    (reg : Flag.RegularCoefficients ρ) {W : Submodule K V} (h : Weights.Stable ρ W) :
    Flag.RegularCoefficients h.restrict := by
  intro e v
  obtain ⟨f,rfl⟩ := e.exists_extend
  exact reg f v.val

theorem orbitSpan_stable (G : AffineGroup K A) (a : A) :
    Weights.Stable G.regularL (orbitSpan G a) := by
  intro g x hx
  have hh := (orbitSpan G a).sub_mem (orbit_stable G a g ⟨x,hx,rfl⟩) hx
  rwa [LinearMap.add_apply,one_apply_eq_self,add_sub_cancel_right] at hh

theorem stable_sup (ρ : Action K (G.Point K) V) {ι : Type} (S : Finset ι)
    (W : ι → Submodule K V) (h : ∀ i, Weights.Stable ρ (W i)) :
    Weights.Stable ρ (S.sup W) := by
  intro g
  change S.sup W ≤ (S.sup W).comap (ρ g)
  exact Finset.sup_le fun i hi x hx => (Finset.le_sup (f := W) hi) (h i g x hx)

theorem faithful_generators {W : Submodule K A} (h : Weights.Stable G.regularL W)
    (hg : Algebra.adjoin K (W : Set A) = ⊤) : Function.Injective h.restrict := by
  intro g k he
  apply inv_injective
  apply Point.ext
  apply AlgHom.ext_of_adjoin_eq_top hg
  intro a ha
  have hh : G.regularL g a = G.regularL k a := congrArg
    (fun T : Module.End K W => (T ⟨a,ha⟩).val) he
  have he' := congrArg (fun z => G.regular z 1) hh
  rwa [G.regular_left,G.regular_left,mul_one,mul_one] at he'

theorem finite_generators (G : AffineGroup K A) [Algebra.FiniteType K A] :
    ∃ W : Submodule K A, Module.Finite K W ∧ Weights.Stable G.regularL W ∧
      Algebra.adjoin K (W : Set A) = ⊤ := by
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  let W := S.sup (orbitSpan G)
  refine ⟨W,Module.Finite.iff_fg.mpr (Submodule.fg_finset_sup _ _ fun a _ =>
    Module.Finite.iff_fg.mp (orbit_finite G a)),stable_sup _ _ _ (orbitSpan_stable G),top_unique ?_⟩
  rw [← hS]
  exact Algebra.adjoin_mono fun a ha => (Finset.le_sup (f := orbitSpan G) ha) (orbit_mem G a)

theorem finite_faithful (G : AffineGroup K A) [Algebra.FiniteType K A] :
    ∃ W : Submodule K A, ∃ ρ : Action K (G.Point K) W, Module.Finite K W ∧
      Flag.RegularCoefficients ρ ∧ Function.Injective ρ := by
  obtain ⟨W,hW,h,hg⟩ := G.finite_generators
  exact ⟨W,h.restrict,hW,(Flag.regular_coefficients G).restrict h,faithful_generators h hg⟩

end
end CharTwo.AffineGroup
