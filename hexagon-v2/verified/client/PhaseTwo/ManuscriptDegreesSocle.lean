import PhaseTwo.ManuscriptDegreesBasis
import PhaseTwo.ManuscriptDegreesPerfect

/-! # The top residue class has trivial character -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

namespace Residue
variable {M : Type} [AddCommGroup M] (u : F.P →+ M)

open Regular

theorem dim_zero_char {I : Ideal B} (hI : I ≠ ⊤) (a : M) :
    dimension red d u I 0 a = if a = 0 then 1 else 0 := by
  let : IsDomain B := (d.cup_normalization red).2
  have h₁ : (1 : B) ∈ part red d u 0 0 := by
    have h := mem_band_of_weight red d u (d.weight_one (G.cupUntwist red.smooth))
    rw [map_zero] at h
    exact ⟨by change G.untwistPart 0 (1 : B);simpa only [map_one] using G.untwistGrading.scalar 1,h⟩
  split
  · next ha =>
    subst a
    have he : part red d u 0 0 = K ∙ (1 : B) := by
      refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h₁))
      obtain ⟨c,hc⟩ := connected _ hx.1
      rw [Algebra.algebraMap_eq_smul_one] at hc
      exact Submodule.mem_span_singleton.mpr ⟨c,hc⟩
    have hj : sub red d u I 0 0 = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨c,rfl⟩ := connected _ hx.1.1
      by_cases hc : c = 0
      · rw [hc,map_zero,Submodule.mem_bot]
      exact (hI (Ideal.eq_top_of_isUnit_mem I hx.2 ((isUnit_iff_ne_zero.mpr hc).map _))).elim
    rw [dimension,he,finrank_span_singleton one_ne_zero,hj,finrank_bot]
    norm_num
  next hn =>
    apply dimension_zero
    intro x hx
    obtain ⟨c,hc⟩ := connected _ hx.1
    rw [Algebra.algebraMap_eq_smul_one] at hc
    have h : x ∈ band red d u 0 := hc ▸ Submodule.smul_mem _ _ h₁.2
    have ht := (pick_same red d u hx.2).symm.trans (pick_other red d u h hn)
    rw [ht]
    exact I.zero_mem

variable [Fintype M]

theorem sum_zero (q : ℤ) :
    ∑ a, dimension red d u ⊥ q a • a = 0 := by
  by_cases h : q < 0
  · simp only [neg_dim red d u ⊥ h,zero_smul,Finset.sum_const_zero]
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
  have he (a : M) : dimension red d u ⊥ q a =
      ∑ i ∈ (d.cupChar red q).coeff.support, if u i = a then (d.cupChar red q).coeff i else 0 := by
    rw [←Finset.sum_filter,←group_sum,grouped]
    rfl
  simp only [he,Finset.sum_smul]
  rw [Finset.sum_comm]
  have hm := congrArg u (zero_mass red d q)
  rw [mass,map_sum,map_zero] at hm
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) hm
  rw [Finset.sum_eq_single (u i),ite_eq_left rfl,map_zsmul]
  · exact fun a _ hn => by rw [ite_eq_right (Ne.symm hn),zero_smul]
  exact fun h => (h (Finset.mem_univ _)).elim

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : σ → Untwist K G.H}
    {e : ℕ} {T : Finset σ}

theorem chain_mass (h : Chain r T) (hr : ∀ i, r i ∈ part red d u e 0)
    (hi : Stable red d u (generated r T))
    (hz : ∀ q, ∑ a, dimension red d u (generated r T) q a • a = 0) :
    ∀ q, ∑ a, dimension red d u (generated r Finset.univ) q a • a = 0 := by
  induction h with
  | done => exact hz
  | @step S i _ hc _ ih =>
    have hg : generated r (insert i S) = over (generated r S) (r i) := by
      rw [generated,Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert,sup_comm]
    have hn := hi.over_ideal red d u (hr i)
    rw [←hg] at hn
    apply ih hn
    intro q
    simp only [hg,regular red d u hi (hr i) hc,sub_smul,Finset.sum_sub_distrib,hz,sub_zero]

theorem quotient_symmetry {N : ℕ} (h : Chain r ∅) (hr : ∀ i, r i ∈ part red d u e 0)
    (hp : PairingAt K r G.untwistPart N) (q : ℤ) (a : M) :
    dimension red d u (generated r Finset.univ) q a =
      dimension red d u (generated r Finset.univ) ((N:ℤ)-q) (-a) := by
  let I := generated r Finset.univ
  by_cases hi : I = ⊤
  · change dimension red d u I _ _ = dimension red d u I _ _
    rw [hi,dimension_zero red d u (I := ⊤) (fun _ _ => trivial),
      dimension_zero red d u (I := ⊤) (fun _ _ => trivial)]
  have hz : generated r ∅ = ⊥ := by simp [generated]
  have ht : Stable red d u (generated r ∅) := by
    rw [hz]
    intro x hx j b
    rw [Ideal.mem_bot] at hx ⊢
    rw [hx,map_zero]
  have hm := chain_mass red d u h hr ht (by rw [hz];exact sum_zero red d u) N
  obtain ⟨f,hf,hd,hs⟩ := hp
  have hI := (numerator red d u h hr).1
  obtain ⟨c,hc⟩ := supported red d u hI hf hd hs
  have he (j : ℤ) (b : M) :
      dimension red d u I j b = dimension red d u I ((N:ℤ)-j) (c-b) := by
    apply le_antisymm (perfect red d u hf hs hc _ _)
    have hl := perfect red d u hf hs hc ((N:ℤ)-j) (c-b)
    rwa [sub_sub_cancel,sub_sub_cancel] at hl
  have hh (b : M) : dimension red d u I N b = if c=b then 1 else 0 := by
    rw [he,sub_self,dim_zero_char red d u hi,sub_eq_zero]
  change ∑ b, dimension red d u I N b • b = 0 at hm
  rw [Finset.sum_eq_single c,hh,ite_eq_left rfl,one_smul] at hm
  · simpa only [hm,zero_sub] using he q a
  · exact fun b _ hn => by rw [hh,ite_eq_right (Ne.symm hn),zero_smul]
  exact fun hn => (hn (Finset.mem_univ _)).elim


end Residue
end Rational

end
end PhaseTwo.ManuscriptDegrees
