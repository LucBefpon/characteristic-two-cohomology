import PhaseTwo.ManuscriptEarlyLocalDerivative
import PhaseTwo.ManuscriptEarlyLocalTangents

/-! # Intertwining maps of regular germs -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Germ

variable {p : A →ₐ[K] K} {q : B →ₐ[K] K} (f : A →ₐ[K] B) (h : q.comp f = p)

def germMap (h : q.comp f = p) : RingAt p →ₐ[K] RingAt q :=
  IsLocalization.liftAlgHom (M := Den p) (f := (η q).comp f)
    (fun s => η_unit q (show (q.comp f) s ≠ 0 by rw [h]; exact s.property))

theorem germMap_base (a : A) : germMap f h (η p a) = η q (f a) := by
  change germMap f h (algebraMap A (RingAt p) a) = _
  exact IsLocalization.lift_eq (M := Den p) (S := RingAt p)
    (g := ((η q).comp f).toRingHom) (fun s => η_unit q
      (show (q.comp f) s ≠ 0 by rw [h]; exact s.property)) a

theorem germMap_eval (a : RingAt p) :
    eval q (germMap f h a) = eval p a := by
  obtain ⟨d,b,hd,hb⟩ := numerator p a
  have he : q (f d) = 1 := (DFunLike.congr_fun h d).trans hd
  have hc := congrArg (germMap f h) hb
  rw [map_mul,map_pow,germMap_base,germMap_base] at hc
  rw [eval_spec q he hc,eval_spec p hd hb]
  exact DFunLike.congr_fun h b

variable [IsDomain A] [IsDomain B] [CharP K 2]

theorem germMap_chain {D : Differential K A} {E : Differential K B}
    (hc : ∀ a, E.d (f a) = f (D.d a)) (a : RingAt p) :
    (differential q E).d (germMap f h a) = germMap f h ((differential p D).d a) := by
  obtain ⟨d,b,hd,hb⟩ := numerator p a
  have he : q (f d) = 1 := (DFunLike.congr_fun h d).trans hd
  have hs := congrArg (germMap f h) hb
  rw [map_mul,map_pow,germMap_base,germMap_base] at hs
  have ht := congrArg (germMap f h) (diff_spec p D hd hb)
  rw [map_mul,map_pow,germMap_base,germMap_base] at ht
  apply (cancel_square q he).mp
  exact (diff_spec q E he hs).trans ((congrArg (η q) (hc b)).trans ht.symm)

open CharTwo.AffineGroup.OrbitRank

def preTangent (h : q.comp f = p) (v : tangentSpace q) : tangentSpace p :=
  ⟨v.val.comp f.toLinearMap,fun a b => by
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
    rw [← DFunLike.congr_fun h a,← DFunLike.congr_fun h b]; exact v.property _ _⟩

theorem germMap_tangent (v : tangentSpace q) (a : RingAt p) :
    (tangent q v).val (germMap f h a) = (tangent p (preTangent f h v)).val a := by
  obtain ⟨d,b,hd,hb⟩ := numerator p a
  have he : q (f d) = 1 := (DFunLike.congr_fun h d).trans hd
  have hs := congrArg (germMap f h) hb
  rw [map_mul,map_pow,germMap_base,germMap_base] at hs
  exact (slope_spec q v he hs).trans (slope_spec p (preTangent f h v) hd hb).symm

end Germ

end
end PhaseTwo.Manuscript.Local
