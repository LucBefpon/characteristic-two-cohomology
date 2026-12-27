import PhaseTwo.ManuscriptLateBracket
import PhaseTwo.ManuscriptLateRadicalAd
import PhaseTwo.DerivedCoverGeneration

/-! # Theorem 12.6, group invariance of the polarization

Every translate is infinitesimally invariant and kills the omitted
summands, hence pairs only opposite torus weights. If the bracket of two weight vectors is nonzero, its
weight can be tested by a coroot. Otherwise either of the original
weights suffices. Thus all torus conjugates fix the form.
-/
namespace PhaseTwo.ManuscriptLate.Metric.Frame
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.ManuscriptLate.SymplecticBlocks
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions PhaseTwo.Span PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P} {x y t : G.lie} (M : Frame d)

theorem translate_test (g : G.Point K) (hx : F.T.Weight a x)
    (ht : t ∈ subgroupLie F.T.τ.range) (y : G.lie) :
    F.T.dChar a t * M.B (localAd g x) (localAd g y) =
      M.B (localAd g t) (localAd g (G.model.ad x y)) := by
  rw [← localAd_ad,← M.invariant,localAd_ad,F.T.tangent_ad ht hx,map_smul,map_smul,
    LinearMap.smul_apply,smul_eq_mul]

theorem translate_orth (g : G.Point K) (hab : a+b ≠ 0)
    (hx : F.T.Weight a x) (hy : F.T.Weight b y) :
    M.B (localAd g x) (localAd g y) = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0,map_zero,map_zero,LinearMap.zero_apply]
  by_cases hy0 : y = 0
  · rw [hy0,map_zero,map_zero]
  by_cases hxa : a ≠ 0 ∧ Quiet d a
  · exact M.quiet_ad g hxa.1 hxa.2 hx _
  by_cases hyb : b ≠ 0 ∧ Quiet d b
  · rw [M.B_swap]
    exact M.quiet_ad g hyb.1 hyb.2 hy _
  by_cases h : G.model.ad x y = 0
  · by_cases ha : a = 0
    · have hb : b ≠ 0 := fun he => hab (by rw [ha,he,zero_add])
      obtain ⟨i,hi⟩ := M.detects hy hy0 (fun hq => hyb ⟨hb,hq⟩)
      have he := M.translate_test g hy (rootAt M.p i).coroot_mem x
      rw [G.model.ad_symm,h,map_zero,map_zero,M.B_swap (localAd g y)] at he
      exact (mul_eq_zero.mp he).resolve_left hi
    obtain ⟨i,hi⟩ := M.detects hx hx0 (fun hq => hxa ⟨ha,hq⟩)
    have he := M.translate_test g hx (rootAt M.p i).coroot_mem y
    rw [h,map_zero,map_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hi
  have ha' : SymplecticBlocks.Active d a := by
    by_cases ha : a = 0
    · exact ha ▸ zero_active
    exact (M.side hx hx0).resolve_left (fun hq => hxa ⟨ha,hq⟩)
  have hb' : SymplecticBlocks.Active d b := by
    by_cases hb : b = 0
    · exact hb ▸ zero_active
    exact (M.side hy hy0).resolve_left (fun hq => hyb ⟨hb,hq⟩)
  obtain ⟨i,hi⟩ := M.detects (hx.ad hy) h (fun hq => hab (M.disjoint (ha'.add hb') hq))
  refine (mul_eq_zero.mp ?_).resolve_left hi
  have ht := (rootAt M.p i).coroot_mem
  rw [F.T.dChar_add ht,add_mul,M.translate_test g hx ht y,M.B_swap (localAd g x),
    M.translate_test g hy ht x,G.model.ad_symm y x,CharTwo.add_self_eq_zero]

theorem torus_weighted (g : G.Point K) (u : TorusPoints K F.rank)
    (hx : F.T.Weight a x) (hy : F.T.Weight b y) :
    M.B (localAd g (localAd (F.T.τ u) x)) (localAd g (localAd (F.T.τ u) y)) =
      M.B (localAd g x) (localAd g y) := by
  rw [hx u,hy u,map_smul,map_smul,map_smul,LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← Units.val_mul,← character_add]
  by_cases h : a+b = 0
  · rw [h,character_zero,Units.val_one,one_mul]
  rw [M.translate_orth g h hx hy,mul_zero]

theorem translate_torus (g : G.Point K) (u : TorusPoints K F.rank) (x y : G.lie) :
    M.B (localAd g (localAd (F.T.τ u) x)) (localAd g (localAd (F.T.τ u) y)) =
      M.B (localAd g x) (localAd g y) := by
  rw [← d.adSplit.sum_proj x]
  simp only [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [← d.adSplit.sum_proj y]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun b _ => M.torus_weighted g u
    (d.weightProj_weight a x) (d.weightProj_weight b y)

def isometries : Subgroup (G.Point K) where
  carrier := {g | ∀ x y : G.lie, M.B (localAd g x) (localAd g y) = M.B x y}
  one_mem' x y := by rw [localAd_one,localAd_one]
  mul_mem' := by
    intro g h hg hh x y
    rw [localAd_mul,localAd_mul,hg,hh]
  inv_mem' := by
    intro g hg x y
    simpa only [← localAd_mul,mul_inv_cancel,localAd_one] using
      (hg (localAd g⁻¹ x) (localAd g⁻¹ y)).symm

include M in
theorem generated : Subgroup.normalClosure (Set.range F.T.τ) = ⊤ := by
  let H := Subgroup.normalClosure (Set.range F.T.τ)
  apply LeviCheck.Position.simple_generate M.red d M.p
  · rintro _ ⟨u,rfl⟩
    exact Subgroup.subset_normalClosure ⟨u,rfl⟩
  intro a ha _ x
  have ht (z : Kˣ) : F.T.τ (cocharacter (d.coroot a) z) ∈ H :=
    Subgroup.subset_normalClosure ⟨_,rfl⟩
  exact ⟨root_in_normal (M.p.root a ha).plus _ (by rw [(d.reflection a ha).1]; decide) ht x,
    root_in_normal (M.p.root a ha).minus _ (by rw [neg_pair,(d.reflection a ha).1]; decide) ht x⟩

theorem B_ad (g : G.Point K) (x y : G.lie) :
    M.B (localAd g x) (localAd g y) = M.B x y := by
  have h : Subgroup.normalClosure (Set.range F.T.τ) ≤ M.isometries := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨_,⟨u,rfl⟩,h⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨v,rfl⟩ := isConj_iff.mp h
    intro p q
    rw [localAd_mul,localAd_mul,localAd_mul,localAd_mul,M.translate_torus,
      ← localAd_mul,← localAd_mul,mul_inv_cancel,localAd_one,localAd_one]
  rw [M.generated] at h
  exact h (Subgroup.mem_top g) x y

end
end PhaseTwo.ManuscriptLate.Metric.Frame
