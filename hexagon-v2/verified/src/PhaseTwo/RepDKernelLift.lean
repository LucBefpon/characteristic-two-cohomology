import PhaseTwo.RepDNil
import PhaseTwo.EtalePresentation

/-!
# The lifting criterion restricted to the identity fiber
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

open _root_.PhaseTwo.Etale

def UniqueLifts (K Q : Type) [Field K] [CommRing Q] [Algebra K Q] : Prop :=
  ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {z : R →ₐ[K] S}, Function.Surjective z → IsNilpotent (RingHom.ker z) →
    ∀ u : Q →ₐ[K] S, ∃! b : Q →ₐ[K] R, z.comp b = u

def KernelLifts (π : L.Hom H) : Prop :=
  ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {z : R →ₐ[K] S}, Function.Surjective z → IsNilpotent (RingHom.ker z) →
    ∀ u : L.Point S, π.point u = 1 →
      ∃! b : L.Point R, Point.extend z b = u ∧ π.point b = 1

theorem kernel_lifting_iff (π : L.Hom H) :
    KernelLifts π ↔ UniqueLifts K (isoKernel π) := by
  constructor
  · intro h R S _ _ _ _ z hz hn u
    let x := kernelPoint π S u
    obtain ⟨b,⟨hb,hk⟩,hu⟩ := h hz hn x.val x.property
    let w : (π.point (R := R)).ker := ⟨b,hk⟩
    let t := (kernelPoint π R).symm w
    have ht : kernelPoint π R t = w := (kernelPoint π R).apply_symm_apply w
    refine ⟨t,(kernelPoint π S).injective (Subtype.ext ?_),?_⟩
    · rw [kernelPoint_natural,ht]
      exact hb
    intro v hv
    apply (kernelPoint π R).injective
    rw [ht]
    apply Subtype.ext
    apply hu
    exact ⟨by rw [← kernelPoint_natural,hv],(kernelPoint π R v).property⟩
  intro h R S _ _ _ _ z hz hn x hx
  let u := (kernelPoint π S).symm ⟨x,hx⟩
  have hu : (kernelPoint π S u).val = x :=
    congrArg Subtype.val ((kernelPoint π S).apply_symm_apply ⟨x,hx⟩)
  obtain ⟨t,ht,ht'⟩ := h hz hn u
  refine ⟨(kernelPoint π R t).val,⟨?_,(kernelPoint π R t).property⟩,?_⟩
  · rw [← kernelPoint_natural,ht,hu]
  rintro w ⟨hw,hk⟩
  let b := (kernelPoint π R).symm ⟨w,hk⟩
  have hb : (kernelPoint π R b).val = w :=
    congrArg Subtype.val ((kernelPoint π R).apply_symm_apply ⟨w,hk⟩)
  have he : z.comp b = u := (kernelPoint π S).injective (Subtype.ext (by
    rw [kernelPoint_natural,hb,hw,hu]))
  exact hb.symm.trans (congrArg (fun a => (kernelPoint π R a).val) (ht' b he))

theorem kernel_lifts_of_lifts (h : Lifts π.pull) : KernelLifts π := by
  intro R S _ _ _ _ z hz hn x hx
  have he : z.comp (1 : H.Point R).eval = x.eval.comp π.pull := by
    change (Point.extend z (1 : H.Point R)).eval = (π.point x).eval
    rw [map_one,hx]
  obtain ⟨b,⟨hb,hb'⟩,hu⟩ := h hz hn _ _ he
  exact ⟨⟨b⟩,⟨Point.ext hb,Point.ext hb'⟩,fun c hc =>
    Point.ext (hu c.eval ⟨congrArg Point.eval hc.1,congrArg Point.eval hc.2⟩)⟩

theorem kernel_lift_unique (h : KernelLifts π) {z : R →ₐ[K] S}
    (hz : Function.Surjective z) (hn : IsNilpotent (RingHom.ker z))
    {u v : L.Point R} (he : Point.extend z u = Point.extend z v)
    (hf : π.point u = π.point v) : u = v := by
  have hu := h hz hn 1 (map_one _)
  apply mul_inv_eq_one.mp
  exact hu.unique ⟨by rw [map_mul,map_inv,he,mul_inv_cancel],
    by rw [map_mul,map_inv,hf,mul_inv_cancel]⟩ ⟨map_one _,map_one _⟩

theorem kernel_lift_correct (h : KernelLifts π) {z : R →ₐ[K] S}
    (hz : Function.Surjective z) (hn : IsNilpotent (RingHom.ker z))
    (v : L.Point R) (x : L.Point S) (he : π.point x = Point.extend z (π.point v)) :
    ∃ u : L.Point R, Point.extend z u = x ∧ π.point u = π.point v := by
  have hk : π.point (x * (Point.extend z v)⁻¹) = 1 := by
    rw [map_mul,map_inv,he]
    exact mul_inv_cancel _
  obtain ⟨y,⟨hy,hy'⟩,_⟩ := h hz hn _ hk
  exact ⟨y*v,by rw [map_mul,hy,inv_mul_cancel_right],by rw [map_mul,hy',one_mul]⟩

end PhaseTwo.Rep
