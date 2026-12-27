import PhaseTwo.CoverCommutatorBase
import PhaseTwo.RepDCommLift

/-!
# Canonical lift of the commutator operation

The difference between two lifts belongs to the scheme kernel, so the
commutator on the source descends to the target. The formula for any
pair of lifts after scalar extension characterizes the resulting operation.
-/
namespace PhaseTwo.CoverCommutator
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 440000

variable {K A B R S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}


theorem shift (hπ : CentralIsogeny π) {a b : Y.Point R}
    (h : π.point a = π.point b) (z : Y.Point R) : ⁅z,a⁆ = ⁅z,b⁆ := by
  have hc := hπ.central R (b⁻¹*a) (by rw [map_mul,map_inv,h,inv_mul_cancel])
  simpa only [mul_inv_cancel_left] using Rep.commutator_shift hc z b

theorem unchanged (hπ : CentralIsogeny π) {a b c d : Y.Point R}
    (hx : π.point a = π.point c) (hy : π.point b = π.point d) : ⁅a,b⁆ = ⁅c,d⁆ := by
  rw [shift hπ hy,← commutatorElement_inv,shift hπ hx,commutatorElement_inv]

theorem descend_pair (hπ : CentralIsogeny π) {x y : G.Point R} {i : R →ₐ[K] S}
    (hi : FaithfullyFlat i.toRingHom) {a b : Y.Point S}
    (ha : π.point a = Point.extend i x) (hb : π.point b = Point.extend i y) :
    ∃ z : Y.Point R, Point.extend i z = ⁅a,b⁆ := by
  have h : Compatible i (⁅a,b⁆).eval := by
    intro W _ _ u v huv
    change (Point.extend u ⁅a,b⁆).eval = (Point.extend v ⁅a,b⁆).eval
    rw [map_commutatorElement,map_commutatorElement]
    apply congrArg Point.eval
    apply unchanged hπ
    · rw [extend_point,extend_point,ha,extend_comp,extend_comp,huv]
    rw [extend_point,extend_point,hb,extend_comp,extend_comp,huv]
  obtain ⟨z,hz⟩ := Rep.compatible_descent hi _ h
  exact ⟨⟨z⟩,Point.ext hz⟩

theorem universal (hπ : CentralIsogeny π) (x y : G.Point R) :
    ∃ z : Y.Point R, π.point z = ⁅x,y⁆ ∧
      ∀ {S : Type} [CommRing S] [Algebra K S] (e : R →ₐ[K] S) (u v : Y.Point S),
        π.point u = Point.extend e x → π.point v = Point.extend e y →
          Point.extend e z = ⁅u,v⁆ := by
  obtain ⟨T,_,_,i,a,b,hi,ha,hb⟩ := pair_lift hπ x y
  obtain ⟨z,hz⟩ := descend_pair hπ hi ha hb
  refine ⟨z,?_,?_⟩
  · apply extend_injective G hi
    rw [← extend_point,hz,map_commutatorElement,map_commutatorElement,ha,hb]
  intro S _ _ e u v hu hv
  obtain ⟨W,_,_,j,w,hj,sq⟩ := square hi e
  apply extend_injective Y hj
  rw [extend_comp,sq,← extend_comp,hz,map_commutatorElement,map_commutatorElement]
  apply unchanged hπ
  · rw [extend_point,extend_point,ha,hu,extend_comp,extend_comp,sq]
  rw [extend_point,extend_point,hb,hv,extend_comp,extend_comp,sq]

/-- The canonical commutator of any lifts, over the base test algebra. -/
def bracket (hπ : CentralIsogeny π) (x y : G.Point R) : Y.Point R :=
  (universal hπ x y).choose

theorem bracket_over (hπ : CentralIsogeny π) (x y : G.Point R) :
    π.point (bracket hπ x y) = ⁅x,y⁆ :=
  (universal hπ x y).choose_spec.1

theorem bracket_lift (hπ : CentralIsogeny π) {x y : G.Point R} (e : R →ₐ[K] S)
    {u v : Y.Point S} (hu : π.point u = Point.extend e x)
    (hv : π.point v = Point.extend e y) : Point.extend e (bracket hπ x y) = ⁅u,v⁆ :=
  (universal hπ x y).choose_spec.2 e u v hu hv

theorem bracket_natural (hπ : CentralIsogeny π) (x y : G.Point R) (e : R →ₐ[K] S) :
    Point.extend e (bracket hπ x y) = bracket hπ (Point.extend e x) (Point.extend e y) := by
  obtain ⟨T,_,_,i,a,b,hi,ha,hb⟩ := pair_lift hπ (Point.extend e x) (Point.extend e y)
  apply extend_injective Y hi
  rw [bracket_lift hπ i ha hb,extend_comp]
  exact bracket_lift hπ (i.comp e) ha hb


end
end PhaseTwo.CoverCommutator
