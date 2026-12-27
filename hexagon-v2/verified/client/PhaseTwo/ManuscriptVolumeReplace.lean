import PhaseTwo.ManuscriptVolumeSingle

/-!
# Covariance of top coefficient under a single exchange
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

variable [Fintype ι] {i : ι}

namespace Dual

theorem diagonal (h : Dual s d) (h' : Dual t e) (hd : finrank K E = 2 ^ Fintype.card ι)
    (he : ∀ j, j ≠ i → t j = s j) (z : E) : d i z = d i (t i) * e i z := by
  simpa only [ite_eq_left,LinearMap.zero_apply,zero_add] using h.chain h' hd he i z

theorem agree (h : Dual s d) (h' : Dual t e) (hd : finrank K E = 2 ^ Fintype.card ι)
    (he : ∀ j, j ≠ i → t j = s j) (l : List ι) (z : E) (hz : e i z = 0) :
    run d l z = run e l z := by
  induction l generalizing z with
  | nil => rfl
  | cons j l ih =>
    have hh : d j z = e j z := by
      by_cases hj : j = i
      · subst j
        rw [h.diagonal h' hd he,hz,mul_zero]
      rw [h.chain h' hd he,ite_eq_right hj,hz,mul_zero,add_zero]
    rw [run,run,LinearMap.comp_apply,LinearMap.comp_apply,hh]
    exact ih _ (by rw [h'.commute hd,hz,map_zero])

theorem replace (h : Dual s d) (h' : Dual t e) (hd : finrank K E = 2 ^ Fintype.card ι)
    (he : ∀ j, j ≠ i → t j = s j) (z : E) :
    top e (d i (t i) * z) = top d z := by
  have hx : d i (t i) ≠ 0 := fun hz =>
    one_ne_zero ((h.self i).symm.trans ((h.diagonal h' hd he _).trans (by rw [hz,zero_mul])))
  have hh : e i (d i (t i)) = 0 :=
    (mul_eq_zero.mp ((h.diagonal h' hd he _).symm.trans (h.square hd i (t i)))).resolve_left hx
  let l := (Finset.univ.erase i).toList
  have hl : (i :: l).Nodup := List.nodup_cons.mpr
    ⟨by simp [l],Finset.nodup_toList _⟩
  have hu : (i :: l).toFinset = Finset.univ := by
    rw [List.toFinset_cons,show l.toFinset = _ from Finset.toList_toFinset _,
      Finset.insert_erase (Finset.mem_univ _)]
  rw [←h'.equals_top hd hl hu,←h.equals_top hd hl hu,run,run,LinearMap.comp_apply,
    LinearMap.comp_apply,h'.product,hh,zero_mul,zero_add,←h.diagonal h' hd he z]
  refine (h.agree h' hd he _ _ ?_).symm
  rw [h.diagonal h' hd he,h'.product,hh,h'.square hd,zero_mul,mul_zero,add_zero]

end Dual

end
end PhaseTwo.ManuscriptVolume
