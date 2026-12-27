import PhaseTwo.ManuscriptEarlyLocalComplete
import PhaseTwo.ManuscriptEarlyLocalMap

/-! # Canonical identification with the completion of the localized ring -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Formal
open PhaseTwo.OrbitFieldGradedLocal

variable {x : A →ₐ[K] K} {y : B →ₐ[K] K} {f : A →ₐ[K] B}
    {S : Type} [CommRing S] [Algebra K S] {z : S →ₐ[K] K} {g : B →ₐ[K] S}

open Germ

theorem local_ext {u v : RingAt x →ₐ[K] B} (h : u.comp (η x) = v.comp (η x)) : u = v := by
  apply AlgHom.ext
  intro a
  obtain ⟨d,b,hd,hb⟩ := numerator x a
  have hu := ((η_unit x (show x d ≠ 0 by rw [hd]; exact one_ne_zero)).pow 2).map u
  have hv (c : A) : u (η x c) = v (η x c) := DFunLike.congr_fun h c
  apply hu.mul_right_inj.mp
  rw [← map_mul,hb,hv,map_pow,hv,← map_pow,← map_mul,hb]

def localArrow (x : A →ₐ[K] K) : Arrow x (Germ.eval x) where
  f := η x
  point := AlgHom.ext (eval_η x)
  jet := by
    intro D _ _ z hz a ha
    have hu : ∀ d : Den x, IsUnit (a d) := by
      intro d
      apply PhaseTwo.Rep.unit_from_residue hz
      change (z.comp a) d ≠ 0
      rw [ha,AlgHom.comp_apply,eval_η]
      exact d.property
    let p : RingAt x →ₐ[K] D := IsLocalization.liftAlgHom (M := Den x) (f := a) hu
    have he : p.comp (η x) = a := by
      apply AlgHom.ext
      intro t
      exact IsLocalization.lift_eq (M := Den x) (S := RingAt x) (g := a.toRingHom) hu t
    refine ⟨p,⟨local_ext ?_,he⟩,fun _ h => local_ext (h.2.trans he.symm)⟩
    rw [AlgHom.comp_assoc,he,ha]

def localIso (x : A →ₐ[K] K) : completion x ≃ₐ[K] completion (Germ.eval x) :=
  iso (localArrow x)

theorem localIso_complete (x : A →ₐ[K] K) (b : A) :
    localIso x (complete x b) = complete (Germ.eval x) (η x b) := rfl

theorem local_point (h : y.comp f = x) :
    (Germ.eval y).comp (germMap f h) = Germ.eval x := AlgHom.ext (germMap_eval f h)

theorem localIso_natural (h : y.comp f = x) (a : completion x) :
    localIso y (pull h a) = pull (local_point h) (localIso x a) := by
  apply Subtype.ext
  funext r
  change jets (localArrow y).point r (jets h r (a.val r)) =
    jets (local_point h) r (jets (localArrow x).point r (a.val r))
  obtain ⟨b,hb⟩ := jet_surj _ _ (a.val r)
  rw [← hb,jets_apply,jets_apply,jets_apply,jets_apply]
  exact congrArg (jet (Germ.eval y) r) (germMap_base f h b).symm

end Formal

end
end PhaseTwo.Manuscript.Local
