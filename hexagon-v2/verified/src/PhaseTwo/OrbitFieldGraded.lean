import PhaseTwo.OrbitFieldFiltration

/-! # Strict graded restriction and its commutation with scalar extension -/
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

namespace GroupForm

def fromGr : G.GrT →ₐ[K] Gr g.filtration :=
  mapGrAlg g.fromTate g.filtered

theorem fromGr_term {n : ℕ} {t : G.T} (ht : t ∈ G.F n) :
    g.fromGr (term G.F n t ht) =
      term g.filtration n (g.fromTate t) (g.filtered n t ht) :=
  mapGrAlg_term _ _ ht

theorem fromGr_strict (q : ℕ) (z : Gr g.filtration) :
    z ∈ grade K g.filtration q ↔ ∃ a ∈ grade K G.F q, g.fromGr a = z := by
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := (mem_grade K _).mp h
    obtain ⟨a,ha,rfl⟩ := (g.order_is_image q _).mp hb
    exact ⟨_,(mem_grade K _).mpr ⟨a,ha,rfl⟩,g.fromGr_term ha⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨b,hb,rfl⟩ := (mem_grade K _).mp ha
  rw [g.fromGr_term]
  exact (mem_grade K _).mpr ⟨_,_,rfl⟩

theorem fromGr_surj : Function.Surjective g.fromGr := by
  intro z
  induction z using gr_induction g.filtration with
  | zero => exact ⟨0,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨v,rfl⟩ := ha
    obtain ⟨w,rfl⟩ := hb
    exact ⟨v+w,map_add _ _ _⟩
  | hom n b hb =>
    obtain ⟨a,ha,rfl⟩ := (g.order_is_image n _).mp hb
    exact ⟨_,g.fromGr_term ha⟩

theorem scalarGr_natural (z : G.GrT) :
    g.scalarGr (g.fromGr z) = Orbit.fromGr (red.extendField L) x (G.scalarGrT L z) := by
  induction z using gr_induction G.F with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom n a ha =>
    rw [g.fromGr_term,scalarGr,Scalar.graded_term,scalarGrT,Scalar.graded_term,Orbit.fromGr_term]
    exact term_congr _ (g.scalar_tate a)

end GroupForm

theorem Forms.image_symbol (z : G.GrT) :
    actualSymbols (red.extendField L) x (f.group.scalarGr (f.group.fromGr z)) =
      f.cone.scalar (f.cone.fromExt (red.extSymbol z)) := by
  rw [GroupForm.scalarGr_natural,Orbit.fromGr_square,red.scalarExt_symbol L,ConeForm.scalar_ext]

end
end PhaseTwo.OrbitField
