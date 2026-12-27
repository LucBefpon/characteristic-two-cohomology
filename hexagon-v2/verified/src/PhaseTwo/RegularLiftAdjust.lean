import PhaseTwo.RegularLiftInfinitesimal

/-!
# Linear operations on infinitesimal families

Any linear operator on functions which keeps the displacement inside
the square-zero ideal induces an operation on the corresponding points.
In particular it may be applied simultaneously to every coordinate.
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {L B C R S Ω Λ : Type} [Field L]
    [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    {Y : AffineGroup L B} {G : AffineGroup L C} {p : R →ₐ[L] S}
    {x y : Y.Point R} {u v : Ω → Y.Point R}

theorem operate (hq : RingHom.ker p ^ 2 = ⊥) (hu : ∀ s, Point.extend p (u s) = 1)
    (T : (Ω → R) →ₗ[L] (Λ → R)) (hT : ∀ b t, T (differences u b) t ∈ RingHom.ker p) :
    ∃ z : Λ → Y.Point R, (∀ t, Point.extend p (z t) = 1) ∧
      ∀ b, differences z b = T (differences u b) := by
  let a (t : Λ) : B →ₐ[L] R := {
    toFun b := (1 : Y.Point R).eval b + T (differences u b) t
    map_add' b c := by
      rw [map_add,differences_add,map_add,Pi.add_apply]
      ring
    map_mul' b c := by
      have e := square_zero hq (hT b t) (hT c t)
      rw [map_mul,differences_mul hq hu,map_add,map_smul,map_smul,Pi.add_apply,
        Pi.smul_apply,Pi.smul_apply,Algebra.smul_def,Algebra.smul_def,Point.one_eval,Point.one_eval]
      linear_combination -e
    map_one' := by
      have he : differences u 1 = 0 := by
        rw [← map_one (algebraMap L B),differences_algebra]
      rw [he,map_zero,Pi.zero_apply,add_zero,map_one]
    map_zero' := by
      have he : differences u 0 = 0 := by
        rw [← map_zero (algebraMap L B),differences_algebra]
      rw [he,map_zero T,Pi.zero_apply,add_zero,map_zero]
    commutes' l := by
      rw [differences_algebra,map_zero,Pi.zero_apply,add_zero,AlgHom.commutes] }
  refine ⟨fun t => ⟨a t⟩,fun t => ?_,fun b => ?_⟩
  · apply Point.ext
    apply AlgHom.ext
    intro b
    change p ((1 : Y.Point R).eval b + T (differences u b) t) = _
    rw [map_add,RingHom.mem_ker.mp (hT b t),add_zero,← Point.extend_eval,map_one]
  funext t
  change (1 : Y.Point R).eval b + T (differences u b) t - (1 : Y.Point R).eval b = _
  rw [add_sub_cancel_left]

theorem project_deviation (π : Y.Hom G) (x : Y.Point R) (b : C) :
    deviation (π.point x) b = deviation x (π.pull b) := by
  unfold deviation
  rw [← Hom.point_eval,← Hom.point_eval,map_one]

variable {E A : Type} [Field E] [CommRing A] [Algebra E A]
    {w : Ω → A →ₐ[E] E} {i : E →+* R}

theorem regular_iff : Family w i u ↔ ∀ b, differences u b ∈ values w i := by
  constructor
  · intro h b
    exact Subalgebra.sub_mem _ (h b) (constant _ _ ((1 : Y.Point R).eval b))
  intro h b
  have e : (fun x => (u x).eval b) =
      differences u b + (fun _ => (1 : Y.Point R).eval b) :=
    funext fun _ => (sub_add_cancel _ _).symm
  rw [e]
  exact Subalgebra.add_mem _ (h _) (constant _ _ _)

end
end PhaseTwo.RegularLift
