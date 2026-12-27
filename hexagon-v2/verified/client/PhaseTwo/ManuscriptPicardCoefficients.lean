import PhaseTwo.ManuscriptPicardKernel

/-!
# Coefficients of the central weights

Group-like coordinates span over a splitting field. The coefficients
constructed by separation are eigenfunctionals for translation, including
when the kernel has no nonidentity geometric points.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

structure Spectrum (N : AffineGroup K C) where
  s : Finset C
  group : ∀ b ∈ s, N.GroupLike b
  atWeight : C → C →ₗ[K] K
  normalize : ∀ b ∈ s, atWeight b b = 1
  decompose : ∀ a, a = ∑ b ∈ s, atWeight b a • b
  eigen : ∀ b ∈ s, ∀ a, CharTwo.slice (atWeight b) (N.Δ a) = atWeight b a • b

theorem isolate (s : Finset C) (hs : ∀ b ∈ s, N.GroupLike b) {b : C} (hb : N.GroupLike b) :
    ∃ μ : C →ₗ[K] K, μ b = 1 ∧ ∀ c ∈ s, c ≠ b → μ c = 0 := by
  let χ := hb.character C N.generic
  have hc : χ.val = b := rfl
  have hi : N.GroupLike χ.inv := character_group ((⟨χ,hb⟩ : Characters N)⁻¹)
  let t := s.image (χ.inv * ·)
  have ht : ∀ x ∈ t, N.GroupLike x := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    have h := hs c hc
    exact ⟨by rw [map_mul,hi.one,h.one,one_mul],by rw [map_mul,hi.mul,h.mul,tmul_mul_tmul]⟩
  obtain ⟨μ,hμ,hkill⟩ := ManuscriptOrbit.Translation.killing N t ht
  let ν := μ.comp (LinearMap.mul K C χ.inv)
  have hv (x : C) : ν x = μ (χ.inv * x) := rfl
  refine ⟨ν,by rw [hv,← hc,χ.inv_val,hμ],fun c hcs hn => ?_⟩
  rw [hv]
  refine hkill _ (Finset.mem_image_of_mem _ hcs) (fun h => hn ?_)
  exact (χ⁻¹.isUnit.mul_right_inj).mp (h.trans (by rw [← hc]; exact χ.inv_val.symm))

theorem Diagonal.spectrum (h : Diagonal N) : Nonempty (Spectrum N) := by
  obtain ⟨s,hs,hspan⟩ := h
  have ex (b : C) : ∃ μ : C →ₗ[K] K, b ∈ s → μ b = 1 ∧ ∀ c ∈ s, c ≠ b → μ c = 0 := by
    by_cases hb : b ∈ s
    · obtain ⟨μ,hμ⟩ := isolate s hs (hs _ hb)
      exact ⟨μ,fun _ => hμ⟩
    exact ⟨0,fun h => (hb h).elim⟩
  choose μ hμ using ex
  have sp (a : C) : a ∈ Submodule.span K (s : Set C) := by rw [hspan]; trivial
  refine ⟨⟨s,hs,μ,fun b hb => (hμ b hb).1,fun a => ?_,fun b hb a => ?_⟩⟩
  · induction sp a using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add,add_smul,Finset.sum_add_distrib,← ha,← hb]
    | smul t a _ ha =>
      simp only [map_smul,smul_assoc,← Finset.smul_sum,← ha]
    | mem c hc =>
      rw [Finset.sum_eq_single_of_mem c hc,(hμ c hc).1,one_smul]
      intro b hb hn
      rw [(hμ b hb).2 c hc (Ne.symm hn),zero_smul]
  induction sp a using Submodule.span_induction with
  | zero => rw [map_zero,map_zero,map_zero,zero_smul]
  | add a c _ _ ha hc => rw [map_add,map_add,ha,hc,map_add,add_smul]
  | smul t a _ ha => rw [map_smul,map_smul,ha,map_smul,smul_assoc]
  | mem c hc =>
    rw [(hs c hc).mul,slice_tmul]
    by_cases h : c = b
    · rw [h]
    rw [(hμ b hb).2 c hc h,zero_smul,zero_smul]

theorem Spectrum.constant (s : Spectrum N) {a : C}
    (h : ∀ b ∈ s.s, b ≠ 1 → s.atWeight b a = 0) :
    a = algebraMap K C (N.ε a) := by
  conv_lhs => rw [s.decompose a]
  conv_rhs => rw [s.decompose a,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul,(s.group b hb).one,smul_eq_mul,mul_one]
  by_cases he : b = 1
  · rw [he,Algebra.smul_def,mul_one]
  rw [h b hb he,zero_smul,map_zero]

end PhaseTwo.ManuscriptPicard.Unipotent
