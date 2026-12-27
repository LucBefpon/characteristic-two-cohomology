import PhaseTwo.HeightLeviHeight

/-! # Absolute height is attained by a torus normalizer translate -/

namespace PhaseTwo.HeightLevi
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

theorem normalizer_matches {z : H.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hz : F.Implements z w.toLinearMap) : Matches (conjugate z⁻¹) w := by
  intro t
  obtain ⟨u,hu,he⟩ := hz.inv_equiv t
  rw [conjugate_at,hu]
  apply congrArg F.T.τ
  apply character_separates_points
  intro a
  rw [← he,character_pull]

theorem conjugate_closed (z : H.Point K) : (conjugate z).ClosedImmersion := by
  intro x
  refine ⟨(conjugate z⁻¹).pull x,?_⟩
  change ((conjugate z).pull.comp (conjugate z⁻¹).pull) x = _
  rw [← conjugate_mul,mul_inv_cancel,conjugate_one]
  rfl

abbrev Movers (F : H.Flag) := {w : F.P ≃ₗ[ℤ] F.P // w.toLinearMap ∈ F.normalizerMaps}

theorem max_height [Infinite K] (d : F.Data) (x : F.P) :
    ∃ w : Movers F, ∀ v : Movers F, d.height (v.val x) ≤ d.height (w.val x) := by
  classical
  let m : Movers F → F.normalizerMaps := fun w => ⟨w.val.toLinearMap,w.property⟩
  have hm : Function.Injective m := fun _ _ he =>
    Subtype.ext (LinearEquiv.ext fun a => DFunLike.congr_fun (congrArg Subtype.val he) a)
  let := F.normalizer_finite
  let := Fintype.ofFinite F.normalizerMaps
  let := Fintype.ofInjective m hm
  let id : Movers F := ⟨LinearEquiv.refl ℤ _,F.normalizerMaps.one_mem⟩
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ
    (fun v : Movers F => d.height (v.val x)) ⟨id,Finset.mem_univ _⟩
  exact ⟨w,fun v => hw v (Finset.mem_univ _)⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem dominant (red : H.Reductive) (d : F.Data) (x : F.P) :
    ∃ (z : H.Point K) (w : F.P ≃ₗ[ℤ] F.P), F.Implements z w.toLinearMap ∧
      d.Dominant (w x) := by
  obtain ⟨w,hw⟩ := max_height d x
  obtain ⟨z,hz⟩ := w.property
  refine ⟨z,w.val,hz,?_⟩
  intro a ha
  let r := LinearEquiv.ofInvolutive (d.rootReflection a)
    (fun b => DFunLike.congr_fun (d.reflection_involution a ha) b)
  let v : Movers F := ⟨w.val.trans r,
    F.normalizerMaps.mul_mem (d.reflection_normalizes a ha) w.property⟩
  have hm := hw v
  change d.height (d.rootReflection a (w.val x)) ≤ _ at hm
  have hp := (d.index_geometry red).1.positive a ha
  rw [d.reflection_apply,Data.height,sub_pair,smul_pair] at hm
  unfold Data.height at hp
  rw [Data.height] at hm
  nlinarith

theorem absolute_invariant (red : H.Reductive) (d : F.Data) {z : H.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} (hz : F.Implements z w.toLinearMap) (x : F.P) :
    absolute d (w x) = absolute d x := by
  apply le_antisymm
  · have he := absolute_le red red (conjugate_closed _) (normalizer_matches hz.inv_equiv)
      d d (w x)
    rwa [w.symm_apply_apply] at he
  exact absolute_le red red (conjugate_closed _) (normalizer_matches hz) d d x

theorem absolute_attained (red : H.Reductive) (d : F.Data) (x : F.P) :
    ∃ (z : H.Point K) (w : F.P ≃ₗ[ℤ] F.P), F.Implements z w.toLinearMap ∧
      d.Dominant (w x) ∧ d.height (w x) = absolute d x := by
  obtain ⟨z,w,hz,hw⟩ := dominant red d x
  exact ⟨z,w,hz,hw,((absolute_eq_iff d _).mpr hw).symm.trans (absolute_invariant red d hz x)⟩

variable {M : Type} [AddCommGroup M] [Module K M]

theorem W_absolute (red : H.Reductive) (d : F.Data) (V : H.Representation M)
    {m : ℤ} {a : F.P} {x : M} (hx : x ∈ d.W V m) (ha : x ∈ d.weight V a)
    (hn : x ≠ 0) : absolute d a ≤ m := by
  obtain ⟨z,w,hz,_,he⟩ := absolute_attained red d a
  rw [← he]
  apply d.W_weight V ((d.split V).level_stable m z x hx) (hz.weight ha)
  intro h
  apply hn
  have h' := congrArg (V.onPoints z⁻¹) h
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at h'

end
end PhaseTwo.HeightLevi
