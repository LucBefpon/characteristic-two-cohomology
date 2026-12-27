import CharTwo.LocalNilGraded
import CharTwo.LocalOffzero

/-!
# Finite length and eventual orbit detection on the cup algebra

This transfers the local result back through the multiplicative bar
comparison. The tests on a class evaluate the specified map evalH
at every point of the adjoint orbit.
-/

theorem CharTwo.Local.nil_finite_injective {K R S : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (e : R →ₐ[K] S) (hi : Function.Injective e)
    [Module.Finite K ↥(nilradical S)] : Module.Finite K ↥(nilradical R) := by
  let f : ↥(nilradical R) →ₗ[K] ↥(nilradical S) :=
    { toFun := fun a => ⟨e a.val,mem_nilradical.mpr ((mem_nilradical.mp a.property).map
        e)⟩
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul e c _) }
  exact Module.Finite.of_injective f
    (fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he)))

namespace CharTwo.AffineGroup
open CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}

omit [Algebra.FiniteType K A] in
theorem local_rsq_zero (G : AffineGroup K A) : G.rsq 0 = 0 :=
  Subtype.ext (show (0 : G.Dual)*0 = 0 from mul_zero _)

theorem poly_origin (G : AffineGroup K A) : Vertex.ZeroOf G.polyD 0 := by
  have h := G.poly_zeroOf 0 G.local_rsq_zero
  rw [map_zero] at h
  exact h

def coneEval (x : G.lie) (hx : G.rsq x = 0) : G.Cone →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (G.model.atVector x) (fun _ h => (G.cone_equations x).mpr hx h)

theorem coneEval_poly (x : G.lie) (hx : G.rsq x = 0) (p : G.Q) :
    coneEval x hx (G.polyD.restrict p) = G.model.atVector x p := rfl

theorem coneEval_evalH (x : G.lie) (hx : G.rsq x = 0) (a : G.H) :
    coneEval x hx (G.evalH a) = rootPoint x hx (G.comparison a) := by
  rw [G.evalH_compare]
  obtain ⟨z,hz⟩ := G.polyD.cls_surjective (G.comparison a)
  rw [← hz,G.polyD.eval_cls,rootPoint_cls,coneEval_poly]

def orbitValues (x : G.lie) (hx : G.rsq x = 0) : G.H →ₐ[K] G.Point K → K :=
  AlgHom.pi (fun g => (coneEval (G := G) (localAd g x) (by rw [localAd_sq,hx,map_zero])).comp
    G.evalH)

theorem orbitValues_apply (x : G.lie) (hx : G.rsq x = 0) (a : G.H) (g : G.Point K)
    (hg : G.rsq (localAd g x) = 0) :
    orbitValues x hx a g = coneEval (localAd g x) hg (G.evalH a) := rfl

variable [IsAlgClosed K]

namespace OffOrigin
variable (h : G.OffOrigin)
include h

theorem nil_finite : Module.Finite K ↥(nilradical G.H) := by
  let := nil_finite_points h.points G.poly_origin
  exact Local.nil_finite_injective (R := G.H) (S := G.polyD.H) (K := K)
    G.comparison.toAlgHom G.comparison.injective

theorem nil_length : IsFiniteLength G.H ↥(nilradical G.H) := by
  let := h.nil_finite
  exact finite_length (K := K)

theorem eval_high :
    ∃ N : ℕ, ∀ n > N, Set.InjOn G.evalH (G.Hq n : Set G.H) := by
  obtain ⟨N,hN⟩ := nil_high G.model.quadratic h.points G.poly_origin
  refine ⟨N,fun n hn a ha b hb he => ?_⟩
  apply G.comparison.injective
  rw [← sub_eq_zero,← map_sub]
  apply hN n hn
  · exact (G.comparison_mem_iff n _).mpr ((G.Hq n).sub_mem ha hb)
  · apply (G.polyD.eval_eq_zero_iff _).mp
    rw [← G.evalH_compare,map_sub,he,sub_self]

end OffOrigin

namespace Flag.Data.Offzero
variable {F : G.Flag} {d : F.Data} {x : G.lie} (h : d.Offzero x) (hx : G.rsq x = 0)
include h

theorem orbit_kernel :
    RingHom.ker (orbitValues x hx) = nilradical G.H := by
  ext a
  rw [RingHom.mem_ker,mem_nilradical]
  constructor
  · intro hz
    rw [← mem_nilradical,← G.evalH_ker,RingHom.mem_ker]
    obtain ⟨p,hp⟩ := G.polyD.restrict_surjective (G.evalH a)
    rw [← hp]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply h.dense
    intro u hu t ht
    let g := (t*u)⁻¹
    have hg : G.rsq (localAd g x) = 0 := by rw [localAd_sq,hx,map_zero]
    have he := (orbitValues_apply x hx a g hg).symm.trans (congrFun hz g)
    rw [← hp,coneEval_poly] at he
    change G.model.atVector ((conjugate ((t*u)⁻¹)⁻¹).tangent x) p = 0 at he
    rwa [inv_inv] at he
  · intro hn
    exact (hn.map (orbitValues x hx)).eq_zero

theorem orbit_high :
    ∃ N : ℕ, ∀ n > N, Set.InjOn (orbitValues x hx) (G.Hq n : Set G.H) := by
  obtain ⟨N,hN⟩ := h.reduced.eval_high
  refine ⟨N,fun n hn a ha b hb he => hN n hn ha hb ?_⟩
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker, G.evalH_ker,← h.orbit_kernel hx,
    RingHom.mem_ker,map_sub,he,sub_self]

end Flag.Data.Offzero
end
end CharTwo.AffineGroup
