import PhaseTwo.OrbitFieldGraded

/-!
# The ground symbol isomorphism is restriction from the scheme tangent cone

The proof first descends the geometric map using strictness. In particular
it makes no assumption about reduction commuting with field extension.
-/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)

namespace Forms

theorem symbols_exist :
    ∃ e : Gr f.group.filtration ≃ₐ[K] f.cone.ring,
      ∀ z, f.cone.scalar (e z) =
        actualSymbols (red.extendField L) x (f.group.scalarGr z) := by
  apply f.group.graded_extends.descend f.cone.scalar_extends
  intro z
  obtain ⟨a,rfl⟩ := f.group.fromGr_surj z
  exact ⟨_,(f.image_symbol a).symm⟩

def symbols : Gr f.group.filtration ≃ₐ[K] f.cone.ring :=
  f.symbols_exist.choose

theorem scalar_symbols (z : Gr f.group.filtration) :
    f.cone.scalar (f.symbols z) =
      actualSymbols (red.extendField L) x (f.group.scalarGr z) :=
  f.symbols_exist.choose_spec z

theorem symbols_val (z : Gr f.group.filtration) :
    (f.symbols z).val = f.vertexMap (grIncl (nZ J) f.group.ring z) := by
  apply f.cone.presentation.scalar_quotient.injective
  rw [← ConeForm.scalar_val,f.scalar_symbols,actualSymbols_val,GroupForm.scalarGr_incl,
      f.geometric_vertex]

theorem symbols_apply (z : G.GrT) :
    f.symbols (f.group.fromGr z) = f.cone.fromExt (red.extSymbol z) := by
  apply f.cone.scalar_extends.injective
  rw [f.scalar_symbols,f.image_symbol]

theorem symbols_term {q : ℕ} {t : G.T} (ht : t ∈ G.F q) :
    f.symbols (term f.group.filtration q (f.group.fromTate t) (f.group.filtered q t ht)) =
      f.cone.fromExt (red.extSymbol (term G.F q t ht)) := by
  rw [← GroupForm.fromGr_term,f.symbols_apply]

theorem symbols_unique (e : Gr f.group.filtration ≃ₐ[K] f.cone.ring)
    (he : ∀ z, e (f.group.fromGr z) = f.cone.fromExt (red.extSymbol z)) : e = f.symbols := by
  apply AlgEquiv.ext
  intro z
  obtain ⟨a,rfl⟩ := f.group.fromGr_surj z
  exact (he a).trans (f.symbols_apply a).symm

theorem leading {q : ℕ} {a : G.FirstExt} (ha : a ∈ G.FirstExtq q) :
    ∃ h : f.equiv (f.cone.fromExt a) ∈ f.group.filtration q,
      f.symbols (term _ q _ h) = f.cone.fromExt a := by
  rw [f.equiv_spec]
  have ht := (splitting_spec red).mem_F ha
  refine ⟨f.group.filtered q _ ht,?_⟩
  have hs : red.extSymbol (term G.F q (splitting red a) ht) = a := by
    rw [← G.orderSumEquiv_nat]
    exact (splitting_spec red).symbol_apply ha
  rw [f.symbols_term ht,hs]

end Forms
end
end PhaseTwo.OrbitField
