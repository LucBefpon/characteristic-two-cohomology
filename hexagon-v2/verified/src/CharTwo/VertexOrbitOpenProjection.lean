import CharTwo.VertexOrbitOpenRow
import CharTwo.VertexOrbitOpenSmooth

/-!
# Infinitesimal smoothness of the quotient projections

We lift an arbitrary section of the source through a square-zero
extension over a prescribed lifted section downstairs. In full
differential rank, translate the prescribed section to the base
point, correct it by infinitesimal motion and translate back.
Conversely smoothness of a homogeneous quotient projection implies
smoothness of its scheme stabilizer.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup Local.Thickening
variable {G : AffineGroup K A} {C : G.SubgroupEquations} {P Q : Target K}

theorem principal_smooth {U : Set B} (h : (represented K U).Smooth) {s : B} (hs : s ∈ U) :
    (affine K (Localization.Away s)).Smooth := by
  intro S T _ _ _ _ u hu hz p
  let q := principal K hs T p
  obtain ⟨x,hx⟩ := h u hu hz q.val
  have hx' : IsUnit (x.val s) := by
    apply Ideal.span_singleton_eq_top.mp
    apply detect_top hu hz
    rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_eq_top]
    exact (show u (x.val s) = q.val.val s from DFunLike.congr_fun
      (congrArg Subtype.val hx) s).symm ▸ q.property
  let w := (principal K hs S).symm ⟨x,hx'⟩
  refine ⟨w,(principal K hs T).injective (Subtype.ext ?_)⟩
  rw [show (affine K (Localization.Away s)).map u w = u.comp w from rfl,principal_natural]
  rw [show principal K hs S w = ⟨x,hx'⟩ from (principal K hs S).apply_symm_apply _]
  exact hx

def Morphism.Smooth (m : Morphism P Q) : Prop :=
  ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (u : S →ₐ[K] T), Function.Surjective u → Small u →
    ∀ (x : P.obj T) (y : Q.obj S), Q.map u y = m.app x → ∃ z : P.obj S,
      P.map u z = x ∧ m.app z = y

theorem Homogeneous.smooth_stabilizer {m : Morphism (groupFunctor G) P}
    (h : Homogeneous C m) (hs : m.Smooth) : C.scheme.Smooth := by
  apply C.smooth_of_lifts
  intro S T _ _ _ _ u hu hz z hz'
  obtain ⟨x,hx,he⟩ := hs u hu hz z (m.app (1 : G.Point S))
    ((unit_map m u).trans ((h.mem z).mpr hz').symm)
  exact ⟨x,(h.mem x).mp he,hx⟩

theorem smooth_parameter [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] [IsDomain B]
    (X : G.AlgebraAction B) (y : B →ₐ[K] K) (s : G.Smooth)
    {D : ℕ} (dense : ∀ b, (∀ g : G.Point K, g.eval (X.orbitAt y b) = 0) → b = 0)
    (hd : ringKrullDim B = D)
    (hr : Module.finrank K (LinearMap.range (X.orbitDifferential y)) = D)
    {i : B →ₐ[K] A} (e : X.orbitAt y = i) (h : Covers i (charts i)) :
    (parameter G h).Smooth := by
  subst i
  intro S T _ _ _ _ u hu hz x q he
  obtain ⟨a,ha⟩ := s u hu hz x.eval
  let g : G.Point S := ⟨a⟩
  have hg : Point.extend u g = x := Point.ext ha
  have hx : u.comp q.val = x.eval.comp (X.orbitAt y) := congrArg Subtype.val he
  have ht : u.comp (X.point q.val g) = Stabilizer.constant T y := by
    rw [X.point_extend,hg,hx,X.orbitAt_comp,←X.point_mul,inv_mul_cancel,X.point_one]
    rfl
  obtain ⟨w,hw,hw'⟩ := AlgebraAction.motion_of_full_rank dense hd hr hz ht
  refine ⟨g*w⁻¹,?_,Subtype.ext ?_⟩
  · change Point.extend u (g*w⁻¹) = x
    rw [map_mul,map_inv,hg,hw,inv_one,mul_one]
  change (g*w⁻¹).eval.comp (X.orbitAt y) = q.val
  rw [X.orbitAt_comp,mul_inv_rev,inv_inv,X.point_mul]
  change X.point (X.point (Stabilizer.constant S y) w) g⁻¹ = q.val
  rw [hw',←X.point_mul,mul_inv_cancel,X.point_one]

end
end CharTwo.OrbitOpen
