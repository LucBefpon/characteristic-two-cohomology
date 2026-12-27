import PhaseTwo.OrbitFieldChange
import PhaseTwo.OrbitFieldFace

/-! # The paired closure posets, functorial over arbitrary fields -/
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

def order (red : G.Reductive) : involutionClosures red ≃o coneClosures red where
  toFun J := ⟨J.val.comap (backward red),by
    obtain ⟨x,hx⟩ := J.property
    exact ⟨x,hx.partner⟩⟩
  invFun I := ⟨I.val.comap (forward red),by
    obtain ⟨x,hx⟩ := I.property
    exact ⟨x,hx.partner⟩⟩
  left_inv J := by
    obtain ⟨_,h⟩ := J.property
    exact Subtype.ext h.pair.group_comap
  right_inv I := by
    obtain ⟨_,h⟩ := I.property
    exact Subtype.ext h.pair.cone_comap
  map_rel_iff' := by
    intro J J'
    obtain ⟨_,h⟩ := J.property
    obtain ⟨_,h'⟩ := J'.property
    exact h.pair.order_iff h'.pair

theorem order_apply (red : G.Reductive) (J : involutionClosures red) :
    (order red J).val = J.val.comap (backward red) := rfl

theorem order_symm (red : G.Reductive) (I : coneClosures red) :
    ((order red).symm I).val = I.val.comap (forward red) := rfl

theorem Forms.order_eq (f : Forms red I J x) (h : J ∈ involutionClosures red) :
    (order red ⟨J,h⟩).val = I := f.cone_comap

theorem group_match (red : G.Reductive) (J : involutionClosures red) (x : Null (G.extendField L)) :
    GroupForm red J.val x ↔ ConeForm red (order red J).val x := by
  refine ⟨fun h => h.partner,fun h => ?_⟩
  have hh := h.partner
  rw [← order_symm,OrderIso.symm_apply_apply] at hh
  exact hh

variable (E : Type) [Field E] [Algebra K E] [CharP E 2]

theorem cone_base_iff :
    I.map (G.scalarCone E red.smooth) ∈ coneClosures (red.extendField E) ↔ I ∈ coneClosures red := by
  let := Algebra.compHom (AlgebraicClosure E) (algebraMap K E)
  let := IsScalarTower.of_compHom K E (AlgebraicClosure E)
  rw [cone_mem_iff (AlgebraicClosure E) (red := red) (I := I),cone_tower red E]
  rfl

theorem group_base_iff :
    J.map (G.scalarI E) ∈ involutionClosures (red.extendField E) ↔ J ∈ involutionClosures red := by
  let := Algebra.compHom (AlgebraicClosure E) (algebraMap K E)
  let := IsScalarTower.of_compHom K E (AlgebraicClosure E)
  rw [group_mem_iff (AlgebraicClosure E) (red := red) (J := J),group_tower red E]
  rfl

theorem Forms.extend (f : Forms red I J x) :
    ∃ y : Null ((G.extendField E).extendField (AlgebraicClosure E)),
      Forms (red.extendField E) (I.map (G.scalarCone E red.smooth)) (J.map (G.scalarI E)) y := by
  let := Algebra.compHom (AlgebraicClosure E) (algebraMap K E)
  let := IsScalarTower.of_compHom K E (AlgebraicClosure E)
  obtain ⟨z,hz⟩ := f.change (AlgebraicClosure E)
  obtain ⟨y,hy⟩ := over E red z
  exact ⟨y,(hy.cone_iff I).mp hz.cone,(hy.group_iff J).mp hz.group⟩

theorem order_extension (red : G.Reductive) (J : involutionClosures red) :
    (order (red.extendField E) ⟨J.val.map (G.scalarI E),(group_base_iff E).mpr J.property⟩).val =
      (order red J).val.map (G.scalarCone E red.smooth) := by
  obtain ⟨_,h⟩ := J.property
  obtain ⟨_,k⟩ := h.pair.extend E
  exact k.cone_comap

theorem inverse_extension (red : G.Reductive) (I : coneClosures red) :
    ((order (red.extendField E)).symm
      ⟨I.val.map (G.scalarCone E red.smooth),(cone_base_iff E).mpr I.property⟩).val =
      ((order red).symm I).val.map (G.scalarI E) := by
  obtain ⟨_,h⟩ := I.property
  obtain ⟨_,k⟩ := h.pair.extend E
  exact k.group_comap

end
end PhaseTwo.OrbitField
