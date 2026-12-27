import PhaseTwo.OrbitGroundFaceOrbit

/-! # Direct sums on a Galois-stable face and on every homogeneous piece -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
variable [FiniteDimensional K E] [IsGalois K E]


namespace Cut
variable (h : Cut s f P)
include h

theorem image_indep : iSupIndep (imageRow s f) := by
  intro a
  by_cases ha : a ∈ active s P
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ hy
    have e : (⨆ j, ⨆ _ : j ≠ a, imageRow s f j) =
        (⨆ j, ⨆ _ : j ≠ a, s.piece j).map f.toLinearMap := by
      simp only [Submodule.map_iSup,imageRow]
    rw [e] at hy
    obtain ⟨y,hy,he⟩ := hy
    have le : (⨆ j, ⨆ _ : j ≠ a, s.piece j) ≤ LinearMap.ker (s.projection a) := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      rintro _ ⟨z,rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (s.projection_orth hj.symm) z)
    have heq : x = 0 := ((s.mem_piece a x).mp hx).symm.trans
      ((h.projection_eq ha (x := y) (y := x) he).symm.trans (LinearMap.mem_ker.mp (le hy)))
    rw [heq,map_zero]
  rw [h.killed ha]
  exact disjoint_bot_left

theorem image_total (hf : Function.Surjective f) :
    (⨆ a : active s P, imageRow s f a.val) = ⊤ := by
  have e : (⨆ a, imageRow s f a) = ⊤ := by
    unfold imageRow
    rw [← Submodule.map_iSup,s.internal.2,Submodule.map_top,LinearMap.range_eq_top.mpr
      (show Function.Surjective f.toLinearMap from hf)]
  refine top_unique (e.symm.le.trans (iSup_le fun a => ?_))
  by_cases ha : a ∈ active s P
  · exact le_iSup (fun i : active s P => imageRow s f i.val) ⟨a,ha⟩
  rw [h.killed ha]
  exact bot_le

theorem image_direct [DecidableEq (active s P)] (hf : Function.Surjective f) :
    DirectSum.IsInternal (fun a : active s P => imageRow s f a.val) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨h.image_indep.comp Subtype.val_injective,h.image_total hf⟩

theorem image_layer {δ : Type} {D : δ → Submodule K R} {deg : I → δ}
    (hd : s.Grade D deg) (k : δ) :
    (D k).map f.toLinearMap =
      ⨆ a : active s P, ⨆ _ : deg (s.choose a.val) = k, imageRow s f a.val := by
  rw [hd.layer_eq]
  simp only [Submodule.map_iSup,← imageRow.eq_def]
  refine le_antisymm (iSup_le fun a => iSup_le fun he => ?_)
    (iSup_le fun a => le_iSup (fun j => ⨆ _ : deg (s.choose j) = k, imageRow s f j) a.val)
  by_cases ha : a ∈ active s P
  · exact le_iSup_of_le (⟨a,ha⟩ : active s P) (le_iSup_of_le he le_rfl)
  rw [h.killed ha]
  exact bot_le

end Cut

end
end PhaseTwo.OrbitGroundFace
