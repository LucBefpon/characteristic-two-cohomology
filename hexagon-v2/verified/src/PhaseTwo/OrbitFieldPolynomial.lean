import PhaseTwo.OrbitFieldComponent
import PhaseTwo.OrbitFieldSymbols
import PhaseTwo.COrderDegree
import PhaseTwo.HeightKernelScalar

/-! # Polynomial pieces of a geometric orbit closure over the original field -/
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
open HeightField

namespace ConeForm

def polynomial (q : ℕ) : Submodule K c.ring :=
  ((G.coneDegree q).map (Presentation.restriction K I).toLinearMap).comap c.ring.val.toLinearMap

theorem polynomial_mem (q : ℕ) (a : c.ring) :
    a ∈ c.polynomial q ↔ c.scalar a ∈ Orbit.polynomial (red.extendField L) x q := by
  obtain ⟨hc,_⟩ := Geometric.reductions (R := L) red
  change a.val ∈ (G.coneDegree q).map (Presentation.restriction K I).toLinearMap ↔
    c.presentation.base a.val ∈
      ((G.extendField L).coneDegree q).map (quotient x.property).toLinearMap
  rw [← mem_ground_extend c.presentation.scalar_quotient,
      HeightKernel.extend_image (G.scalarCone_extends L red.smooth) c.presentation.scalar_quotient
        (p := Presentation.restriction K I) (q := quotient x.property)
        (fun b => (c.presentation.base_res b).symm),cone_degree_base red L]

theorem ext_piece_base (q : ℕ) :
    extendSpace c.scalar_extends ((G.FirstExtq q).map c.fromExt.toLinearMap) =
      Orbit.polynomial (red.extendField L) x q := by
  have hb : extendSpace (G.scalarExt_extends L) (G.FirstExtq q) =
      (G.extendField L).FirstExtq q := G.extendExt_degree L q
  rw [HeightKernel.extend_image (G.scalarExt_extends L) c.scalar_extends
    (p := c.fromExt) (q := Orbit.fromExt (red.extendField L) x) (fun b => (c.scalar_ext b).symm),hb]
  exact Submodule.ext fun a => (Orbit.polynomial_lift _ _ q a).symm

theorem polynomial_lift (q : ℕ) (a : c.ring) :
    a ∈ c.polynomial q ↔ ∃ z ∈ G.FirstExtq q, c.fromExt z = a := by
  rw [c.polynomial_mem,← c.ext_piece_base,mem_ground_extend]
  rfl

theorem polynomial_base (q : ℕ) :
    extendSpace c.scalar_extends (c.polynomial q) = Orbit.polynomial (red.extendField L) x q := by
  have he : c.polynomial q = (G.FirstExtq q).map c.fromExt.toLinearMap :=
    Submodule.ext fun a => c.polynomial_lift q a
  rw [he,c.ext_piece_base]

end ConeForm

theorem Forms.symbols_degree (q : ℕ) (z : Gr f.group.filtration) :
    f.symbols z ∈ f.cone.polynomial q ↔ z ∈ grade K f.group.filtration q := by
  rw [ConeForm.polynomial_lift,GroupForm.fromGr_strict]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨b,rfl⟩ := red.extSymbol.surjective a
    exact ⟨b,(red.extSymbol_degree q b).mp ha,f.symbols.injective ((f.symbols_apply b).trans he)⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,(red.extSymbol_degree q a).mpr ha,(f.symbols_apply a).symm⟩

theorem Forms.lift (q : ℕ) {a : f.cone.ring} (ha : a ∈ f.cone.polynomial q) :
    ∃ h : f.equiv a ∈ f.group.filtration q, f.symbols (term _ q _ h) = a := by
  obtain ⟨b,hb,rfl⟩ := (f.cone.polynomial_lift q _).mp ha
  exact f.leading hb

end
end PhaseTwo.OrbitField

