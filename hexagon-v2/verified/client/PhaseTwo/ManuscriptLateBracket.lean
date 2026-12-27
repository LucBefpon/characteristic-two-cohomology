import PhaseTwo.ManuscriptLateRadical
import CharTwo.LocalToralSquare

/-! # Theorem 12.6, infinitesimal invariance of the polarization

Pairing the Jacobi identity with simple coroots determines the three
cyclic pairings of a root triangle. In characteristic two the two
character differentials are independent as soon as the two roots
and their sum are all detected.
-/
namespace PhaseTwo.ManuscriptLate.Metric.Frame
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.ManuscriptLate.SymplecticBlocks
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions PhaseTwo.Span
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b c : F.P} {x y z t : G.lie} (M : Frame d)

theorem bracket_pos (ha : a ∈ d.roots) (hx : F.T.Weight a x) (hy : F.T.Weight (-a) y)
    (ht : t ∈ subgroupLie F.T.τ.range) :
    M.B (G.model.ad x y) t = F.T.dChar a t * M.B x y := by
  obtain ⟨u,rfl⟩ := M.lines.plus a ha x hx
  obtain ⟨v,rfl⟩ := M.lines.minus a ha y hy
  rw [map_smul,G.model.ad_symm,map_smul,map_smul,Root.coroot_bracket _ ha]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,M.B_coroot ha ht,M.B_root ha]
  ring

theorem bracket_toral (hx : F.T.Weight a x) (hy : F.T.Weight b y)
    (ht : t ∈ subgroupLie F.T.τ.range) :
    M.B (G.model.ad x y) t = F.T.dChar a t * M.B x y := by
  by_cases h : a+b = 0
  · have hb : b = -a := eq_neg_of_add_eq_zero_right h
    subst b
    by_cases ha : a = 0
    · subst a
      rw [neg_zero] at hy
      rw [F.T.tangent_ad (M.rank.central _ hx) hy,F.T.dChar_zero (M.rank.central _ hx),
        zero_smul,map_zero,LinearMap.zero_apply,F.T.dChar_zero ht,zero_mul]
    by_cases he : x = 0
    · rw [he,G.model.ad_symm,map_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,mul_zero]
    rcases M.rank.support a ha x he hx with hp|hn
    · exact M.bracket_pos hp hx hy ht
    rw [G.model.ad_symm,M.bracket_pos hn hy (by rwa [neg_neg]) ht,F.T.dChar_neg ht,
      CharTwo.neg_eq,M.B_swap y x]
  rw [M.B_orth (by rwa [add_zero]) (hx.ad hy) (F.T.tangent_weight_zero ht),
    M.B_orth h hx hy,mul_zero]

theorem detects (hx : F.T.Weight a x) (hx0 : x ≠ 0) (hq : ¬ Quiet d a) :
    ∃ i : Node d, F.T.dChar a (rootAt M.p i).corootTangent ≠ 0 := by
  have ht {u : F.P} (hp : u ∈ d.roots) (hu : ¬ Quiet d u) :
      ∃ i : Node d, (Lattice.pair u (d.coroot i.val) : K) ≠ 0 := by
    have ho := ((split_root M.rank.support M.nd hp).resolve_left (fun h => hu h.1)).2.1
    by_contra! h
    apply ho
    intro i
    have hi := h i
    rw [CharP.intCast_eq_zero_iff K 2] at hi
    simpa only [even_iff_two_dvd,Nat.cast_ofNat] using hi
  have ha : a ≠ 0 := fun e => hq (e ▸ zero_quiet)
  rcases M.rank.support a ha x hx0 hx with hp|hn
  · obtain ⟨i,hi⟩ := ht hp hq
    exact ⟨i,by rw [Root.coroot_pair]; exact hi⟩
  obtain ⟨i,hi⟩ := ht hn (fun e => hq (by simpa only [neg_neg] using e.neg))
  rw [neg_pair,Int.cast_neg,neg_ne_zero] at hi
  exact ⟨i,by rw [Root.coroot_pair]; exact hi⟩

theorem binary (a : F.P) (i : Node d) :
    F.T.dChar a (rootAt M.p i).corootTangent = 0 ∨
      F.T.dChar a (rootAt M.p i).corootTangent = 1 := by
  have he := F.T.dChar_sq (rootAt M.p i).coroot_mem a
  rw [Root.coroot_square] at he
  rw [sq] at he
  by_cases h : F.T.dChar a (rootAt M.p i).corootTangent = 0
  · exact Or.inl h
  exact Or.inr (mul_left_cancel₀ h (he.symm.trans (mul_one _).symm))

theorem jacobi_toral (hx : F.T.Weight a x) (hy : F.T.Weight b y) (hz : F.T.Weight c z)
    (ht : t ∈ subgroupLie F.T.τ.range) :
    F.T.dChar a t * (M.B x (G.model.ad y z) + M.B (G.model.ad x y) z) =
    F.T.dChar b t * (M.B y (G.model.ad x z) + M.B (G.model.ad x y) z) := by
  have h := congrArg (fun v => M.B v t) (G.model.ad_ad y x z)
  simp only [map_add,LinearMap.add_apply] at h
  rw [M.bracket_toral hy (hx.ad hz) ht,M.bracket_toral (hy.ad hx) hz ht,
    M.bracket_toral hx (hy.ad hz) ht,F.T.dChar_add ht,G.model.ad_symm y x] at h
  rw [mul_add,mul_add,h,add_mul]
  rw [add_assoc (_ * _) (_ * _) (_ * _),add_comm (_ * _) (_ * _ + _ * _),
    add_assoc (_ * _ + _ * _),CharTwo.add_self_eq_zero,add_zero,add_comm]

theorem weighted (hx : F.T.Weight a x) (hy : F.T.Weight b y) (hz : F.T.Weight c z) :
    M.B (G.model.ad x y) z = M.B x (G.model.ad y z) := by
  by_cases he : a+b+c = 0
  case neg =>
    rw [M.B_orth he (hx.ad hy) hz,M.B_orth (by rwa [← add_assoc]) hx (hy.ad hz)]
  by_cases hx0 : x = 0
  · rw [hx0,G.model.ad_symm,map_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]
  by_cases hz0 : z = 0
  · rw [hz0,map_zero,map_zero,map_zero]
  by_cases ha : a = 0
  · subst a
    have ht := M.rank.central _ hx
    rw [F.T.tangent_ad ht hy,map_smul,LinearMap.smul_apply,smul_eq_mul,M.B_swap x,
      M.bracket_toral hy hz ht]
  by_cases hc : c = 0
  · subst c
    have ht := M.rank.central _ hz
    have hb : b = -a := eq_neg_of_add_eq_zero_right (by simpa only [add_zero] using he)
    rw [M.bracket_toral hx hy ht,G.model.ad_symm y z,F.T.tangent_ad ht hy,map_smul,
      smul_eq_mul,hb,F.T.dChar_neg ht,CharTwo.neg_eq]
  by_cases hy0 : y = 0
  · rw [hy0,map_zero,map_zero,LinearMap.zero_apply,G.model.ad_symm (0 : G.lie),map_zero,map_zero]
  by_cases hq : Quiet d a
  · have hq' := M.transfer hy hz hy0 hz0 ha he hq
    rw [M.B_swap,M.quiet_root hc hq' hz,M.quiet_root ha hq hx]
  have hq' : ¬ Quiet d c := fun h => hq (M.transfer hy hx hy0 hx0 hc
    (by rw [add_comm c b,add_assoc,add_comm c a,← add_assoc,add_comm b a]; exact he) h)
  obtain ⟨i,hi⟩ := M.detects hx hx0 hq
  obtain ⟨j,hj⟩ := M.detects hz hz0 hq'
  have hi' := (M.binary a i).resolve_left hi
  have hj' : F.T.dChar a (rootAt M.p j).corootTangent +
      F.T.dChar b (rootAt M.p j).corootTangent ≠ 0 := by
    have ht := (rootAt M.p j).coroot_mem
    rw [← F.T.dChar_add ht,eq_neg_of_add_eq_zero_left he,F.T.dChar_neg ht,neg_ne_zero]
    exact hj
  have H (k : Node d) := M.jacobi_toral hx hy hz (rootAt M.p k).coroot_mem
  have h := H i
  rw [hi',one_mul] at h
  have hf : M.B x (G.model.ad y z) + M.B (G.model.ad x y) z = 0 := by
    rcases M.binary a j with h₁|h₁ <;> rcases M.binary b j with h₂|h₂
    · exact (hj' (by rw [h₁,h₂,add_zero])).elim
    · have hh := H j
      rw [h₁,h₂,zero_mul,one_mul] at hh
      rw [h,← hh,mul_zero]
    · have hh := H j
      rwa [h₁,h₂,one_mul,zero_mul] at hh
    exact (hj' (by rw [h₁,h₂,CharTwo.add_self_eq_zero])).elim
  simpa only [CharTwo.neg_eq] using (eq_neg_of_add_eq_zero_right hf)

theorem invariant (x y z : G.lie) :
    M.B (G.model.ad x y) z = M.B x (G.model.ad y z) := by
  rw [G.model.ad_symm x y,← d.adSplit.sum_proj x]
  simp only [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [G.model.ad_symm,G.model.ad_symm y z,← d.adSplit.sum_proj y]
  simp only [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [G.model.ad_symm z,← d.adSplit.sum_proj z]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun c _ => M.weighted
    (d.weightProj_weight a x) (d.weightProj_weight b y) (d.weightProj_weight c z)

end
end PhaseTwo.ManuscriptLate.Metric.Frame
