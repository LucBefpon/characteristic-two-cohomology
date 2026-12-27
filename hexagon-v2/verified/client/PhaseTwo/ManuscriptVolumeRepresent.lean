import PhaseTwo.ManuscriptVolumeRegular

/-!
# Every relative functional is represented by a unique rational multiple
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
variable {R : Type} [CommRing R] [Algebra R E] [Fintype ι]
    {J : (ι → R) → R} {x y : ι → R}

variable [IsFractionRing R E]

namespace Frames
variable (f : Frames K E J)
    {g : E →ₗ[K] E}

theorem unique (hx : J x ≠ 0) {u v : E}
    (h : ∀ z, f.localTrace x (u*z) = f.localTrace x (v*z)) : u = v := by
  by_contra hn
  obtain ⟨r,hr⟩ := f.nontrivial hx
  have hh := h (r/(u-v))
  rw [← sub_eq_zero,←map_sub,←sub_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hn),hr] at hh
  exact one_ne_zero hh

theorem represents [CharP E 2] (hx : J x ≠ 0)
    (hg : ∀ z, g z ∈ Set.range (algebraMap K E)) :
    ∃ u : E, (∀ z, f.localTrace x (u*z) = g z) ∧
      algebraMap R E (J x) * u =
      ∑ I : Finset ι, g (mono (algebraMap R E ∘ x) I) *
        mono (algebraMap R E ∘ x) (Finset.univ \ I) := by
  let s := algebraMap R E ∘ x
  let w := ∑ I : Finset ι, g (mono s I) * mono s (Finset.univ \ I)
  let u := w / algebraMap R E (J x)
  have he : algebraMap R E (J x) * u = w :=
    mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hx)
  refine ⟨u,?_,he⟩
  suffices (f.localTrace x).comp (LinearMap.mul K E u) = g from DFunLike.congr_fun this
  apply (f.chart x hx).test f.size
  intro I
  change f.localTrace x (u * mono s I) = g (mono s I)
  rw [at_frame,←mul_assoc,he]
  unfold w
  rw [Finset.sum_mul,map_sum,Finset.sum_eq_single I]
  · obtain ⟨c,hc⟩ := hg (mono s I)
    rw [←hc,mul_assoc,←Algebra.smul_def,map_smul,(f.chart x hx).pairing f.size,ite_eq_left rfl,
      Algebra.smul_def,mul_one]
  · intro L _ hl
    obtain ⟨c,hc⟩ := hg (mono s L)
    rw [←hc,mul_assoc,←Algebra.smul_def,map_smul,(f.chart x hx).pairing f.size,ite_eq_right hl,
      smul_zero]
  exact fun h => (h (Finset.mem_univ _)).elim

end Frames

end
end PhaseTwo.ManuscriptVolume
