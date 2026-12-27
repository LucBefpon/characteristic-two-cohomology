import PhaseTwo.OrbitFieldSymbols

/-! # The rational action induced on the associated graded of the invariant ring -/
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

theorem order_stable (q : ℕ)
    (b : g.ring) (hb : b ∈ g.filtration q) (u : G.Dual) :
    (g.representation).rep.action u b ∈ g.filtration q := by
  obtain ⟨a,ha,rfl⟩ := (g.order_is_image q b).mp hb
  rw [Equivariant.on_rep (g.tate_equiv)]
  exact g.filtered _ _ (G.tate_filtered red.smooth ha u)

def InducedOrder
    (X : G.AlgebraAction (Gr (g.filtration))) : Prop :=
  ∀ (q : ℕ) (b : g.ring) (hb : b ∈ g.filtration q) (u : G.Dual),
    X.rep.action u (term (g.filtration) q b hb) =
      term (g.filtration) q _ (order_stable g q b hb u)

variable {g} in
theorem InducedOrder.unique {X Y : G.AlgebraAction (Gr (g.filtration))}
    (h : InducedOrder g X) (k : InducedOrder g Y) : X.ρ = Y.ρ := by
  apply AlgHom.ext
  intro z
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  change X.rep.action (Dual.ofLin G u) z = Y.rep.action (Dual.ofLin G u) z
  induction z using gr_induction (g.filtration) with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | hom q b hb => exact (h q b hb _).trans (k q b hb _).symm

theorem order_intertwines
    {X : G.AlgebraAction G.GrT} (hX : G.InducedGrAction X)
    {Y : G.AlgebraAction (Gr (f.group.filtration))} (hY : Y.Equivariant (f.cone.representation)
      (f.symbols).toAlgHom) (he : X.Equivariant G.extAction red.extSymbol.toAlgHom) :
    X.Equivariant Y (f.group.fromGr) ∧ InducedOrder f.group Y := by
  have h : X.Equivariant Y (f.group.fromGr) := by
    apply equivariant_action.mpr
    intro u z
    apply (f.symbols).injective
    change (f.symbols).toAlgHom _ = _
    rw [← hY.on_rep,AlgEquiv.coe_toAlgHom,f.symbols_apply,f.symbols_apply,
      Equivariant.on_rep (f.cone.ext_equiv)]
    exact congrArg (f.cone.fromExt) (he.on_rep u z)
  refine ⟨h,?_⟩
  intro q b hb u
  obtain ⟨a,ha,rfl⟩ := (f.group.order_is_image q _).mp hb
  obtain ⟨hu,hu'⟩ := hX q a ha u
  rw [← f.group.fromGr_term ha,h.on_rep,hu',GroupForm.fromGr_term]
  exact term_congr _ (Equivariant.on_rep (f.group.tate_equiv) u a).symm

theorem order_action :
    ∃ Y : G.AlgebraAction (Gr (f.group.filtration)), InducedOrder f.group Y ∧
      RationalIso Y (f.cone.representation) (f.symbols) ∧
      ∀ X : G.AlgebraAction G.GrT, G.InducedGrAction X → X.Equivariant Y (f.group.fromGr) := by
  let e := f.symbols
  obtain ⟨Y,hy⟩ := exists_of_injective (f.cone.representation) e.toAlgHom e.injective
    (fun _ _ => e.surjective _)
  obtain ⟨X,hX,he⟩ := red.extSymbol_rational
  obtain ⟨hr,hi⟩ := order_intertwines f hX hy he.1
  refine ⟨Y,hi,⟨hy,hy.reverse⟩,?_⟩
  intro W hw
  apply equivariant_action.mpr
  intro u z
  rw [hr.on_rep]
  have h : X.rep.action u z = W.rep.action u z :=
    congrArg (Bar.FiniteGroup.slice u.lin) (DFunLike.congr_fun (hX.unique hw) z)
  rw [h]


end
end PhaseTwo.OrbitField
