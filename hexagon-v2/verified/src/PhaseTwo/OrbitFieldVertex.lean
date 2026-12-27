import PhaseTwo.OrbitFieldInitial
import PhaseTwo.OrbitFieldOrder

/-!
# The order isomorphism is the embedded reduced tangent cone at one

The kernel on the scheme tangent cone is detected exactly by squaring.
This also controls the nilpotents over imperfect fields.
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

theorem Forms.initial_square (f : Forms red I J x) (p : G.Q) :
    initialMap G J p ^ 2 = 0 ↔ G.polyD.restrict p ∈ I := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  let s : G.Smooth := red.smooth
  let r := red.extendField L
  have h : J.map (G.scalarI L) = groupIdeal r x := f.group
  rw [← (vertex_extends h).injective.eq_iff,map_zero,map_pow,vertex_natural h s,
    ← (G.scalarCone_extends L s).map_mem_iff,G.scalarCone_restrict]
  rw [show I.map (G.scalarCone L s) = coneIdeal x from f.cone,coneIdeal,← quotient_zero,
    ← embedded r x,← tangentMap_zero]

theorem Forms.initial_nilpotent (f : Forms red I J x) (p : G.Q) :
    IsNilpotent (initialMap G J p) ↔ G.polyD.restrict p ∈ I := by
  refine ⟨?_,fun h => ⟨2,(f.initial_square p).mpr h⟩⟩
  rintro ⟨n,hn⟩
  apply f.cone.prime.isRadical
  refine ⟨n,?_⟩
  rw [← map_pow,← f.initial_square,map_pow,hn,zero_pow (by decide : 2 ≠ 0)]

theorem Forms.initial_radical (f : Forms red I J x) :
    (RingHom.ker (initialMap G J).toRingHom).radical = I.comap G.polyD.restrict.toRingHom := by
  ext p
  change (∃ n : ℕ, initialMap G J (p ^ n) = 0) ↔ G.polyD.restrict p ∈ I
  rw [← f.initial_nilpotent]
  simp only [IsNilpotent,map_pow]

theorem tangent_order (red : G.Reductive) (J : involutionClosures red) :
    (RingHom.ker (initialMap G J.val).toRingHom).radical =
      (order red J).val.comap G.polyD.restrict.toRingHom := by
  obtain ⟨_,h⟩ := J.property
  exact h.pair.initial_radical

namespace Forms
variable (f : Forms red I J x)

def vertexMap : Gr (adic (nZ J)) →ₐ[K] G.Cone ⧸ I :=
  let u := (restriction K I).comp G.polyD.restrict
  let e := Ideal.quotientKerAlgEquivOfSurjective (initialMap_surj red.smooth J)
  (Ideal.Quotient.liftₐ _ u fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr
    ((f.initial_square p).mp (by rw [show initialMap G J p = 0 from hp,
      zero_pow (by decide : 2 ≠ 0)]))).comp e.symm.toAlgHom

theorem vertex_initial (p : G.Q) :
    f.vertexMap (initialMap G J p) = restriction K I (G.polyD.restrict p) := by
  rw [vertexMap,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
    Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
  rfl

theorem vertex_surj : Function.Surjective f.vertexMap := by
  intro a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective b
  exact ⟨_,f.vertex_initial p⟩

theorem vertex_zero (a : Gr (adic (nZ J))) : f.vertexMap a = 0 ↔ a ^ 2 = 0 := by
  obtain ⟨p,rfl⟩ := initialMap_surj red.smooth J a
  rw [vertex_initial,f.initial_square]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem vertex_ker : RingHom.ker f.vertexMap = nilradical (Gr (adic (nZ J))) := by
  let := f.cone.prime
  ext a
  rw [RingHom.mem_ker,mem_nilradical]
  exact ⟨fun h => ⟨2,(f.vertex_zero a).mp h⟩,fun h => (h.map f.vertexMap).eq_zero⟩

def reduction : (Gr (adic (nZ J)) ⧸ nilradical (Gr (adic (nZ J)))) ≃ₐ[K] (G.Cone ⧸ I) :=
  (Ideal.quotientEquivAlgOfEq K f.vertex_ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective f.vertex_surj)

theorem reduction_mk (a : Gr (adic (nZ J))) :
    f.reduction (Ideal.Quotient.mk _ a) = f.vertexMap a := by
  rw [reduction,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

theorem geometric_vertex (a : Gr (adic (nZ J))) :
    f.cone.presentation.base (f.vertexMap a) =
      tangentMap (red.extendField L) x (vertex f.group a) := by
  obtain ⟨p,rfl⟩ := initialMap_surj red.smooth J a
  rw [vertex_initial,Presentation.base_res,vertex_natural f.group red.smooth,embedded,
    G.scalarCone_restrict]

end Forms
end
end PhaseTwo.OrbitField
