import PhaseTwo.OrbitFieldClosures
import PhaseTwo.SquarePairAction

/-!
# Equations for the paired closures before and after scalar extension

The orbit morphism takes values in G's coordinate algebra. Pairing
therefore tests the whole orbit, including over finite ground fields.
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
variable {p : G.Cone →ₐ[K] K} {q : G.Involutions →ₐ[K] K}

theorem paired_orbit (h : Paired red p q) :
    Paired red ((G.coneAction red.smooth).orbitAt p)
      ((G.involutionAction red.smooth).orbitAt q) :=
  (h.map (Algebra.ofId K A)).act G.generic⁻¹

theorem pull_forward [IsReduced A] (h : Paired red p q) (b : G.Involutions) :
    forward red b ∈ ideal (G.coneAction red.smooth) p ↔
      b ∈ ideal (G.involutionAction red.smooth) q := by
  change (G.coneAction red.smooth).orbitAt p (forward red b) = 0 ↔
    (G.involutionAction red.smooth).orbitAt q b = 0
  rw [(paired_orbit h).forward_eq]
  exact ⟨fun e => IsNilpotent.eq_zero ⟨2,e⟩,fun e => by rw [e]; exact zero_pow (by decide)⟩

theorem pull_backward [IsReduced A] (h : Paired red p q) (a : G.Cone) :
    backward red a ∈ ideal (G.involutionAction red.smooth) q ↔
      a ∈ ideal (G.coneAction red.smooth) p := by
  change (G.involutionAction red.smooth).orbitAt q (backward red a) = 0 ↔
    (G.coneAction red.smooth).orbitAt p a = 0
  rw [(paired_orbit h).backward_eq]
  exact ⟨fun e => IsNilpotent.eq_zero ⟨2,e⟩,fun e => by rw [e]; exact zero_pow (by decide)⟩

theorem Forms.forward_mem (f : Forms red I J x) (b : G.Involutions) :
    forward red b ∈ I ↔ b ∈ J := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  let := (red.extendField L).domain
  rw [← (G.scalarCone_extends L red.smooth).map_mem_iff,
    ← (G.scalarI_extends L).map_mem_iff,f.cone,f.group,forward_field,cone_eq red.smooth]
  exact pull_forward (exponential (red.extendField L) x) _

theorem Forms.backward_mem (f : Forms red I J x) (a : G.Cone) :
    backward red a ∈ J ↔ a ∈ I := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  let := (red.extendField L).domain
  rw [← (G.scalarI_extends L).map_mem_iff,
    ← (G.scalarCone_extends L red.smooth).map_mem_iff,f.group,f.cone,backward_field,cone_eq red.smooth]
  exact pull_backward (exponential (red.extendField L) x) _

theorem Forms.on_mem (f : Forms red I J x) (a : G.FirstExt) :
    onCone red a ∈ I ↔ onGroup red a ∈ J := by
  rw [← f.forward_mem,forward_group]
  exact ⟨fun h => I.pow_mem_of_mem h 2 (by decide),fun h => f.cone.prime.isRadical ⟨2,h⟩⟩

theorem Forms.cone_comap (f : Forms red I J x) : J.comap (backward red) = I :=
  Ideal.ext f.backward_mem

theorem Forms.group_comap (f : Forms red I J x) : I.comap (forward red) = J :=
  Ideal.ext f.forward_mem

theorem Forms.order_iff {E : Type} [Field E] [Algebra K E] [CharP E 2] [IsAlgClosed E]
    {y : Null (G.extendField E)} {I' : Ideal G.Cone} {J' : Ideal G.Involutions}
    (f : Forms red I J x) (g : Forms red I' J' y) : I ≤ I' ↔ J ≤ J' :=
  ⟨fun h b hb => (g.forward_mem b).mp (h ((f.forward_mem b).mpr hb)),
    fun h a ha => (g.backward_mem a).mp (h ((f.backward_mem a).mpr ha))⟩

end
end PhaseTwo.OrbitField
