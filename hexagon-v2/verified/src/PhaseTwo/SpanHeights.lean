import PhaseTwo.SpanSeparate

/-! # The highest short line on the component module -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {c : F.P}

theorem Stable.term (hs : Stable G W) (d : F.Data) (ha : a ≠ 0) (q : F.Parameter a)
    {v : G.lie} (hv : v ∈ W) (hw : F.T.Weight b v) (i : ℕ) :
    q.term v i ∈ W := by
  obtain ⟨N,hN,he⟩ := q.expansion_large v (i+1)
  have h : d.weightProj (b + (i : ℤ) • a) (localAd (q.u 1) v) ∈ W :=
    d.adSplit.proj_mem (S := W) (fun t _ _ ht => hs t ht) (hs _ hv) _
  rw [he,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))] at h
  · rwa [one_pow,one_smul,d.weightProj_same (q.term_weight hw i)] at h
  intro j _ hj
  rw [one_pow,one_smul,d.weightProj_other _ (q.term_weight hw j)]
  intro hh
  have ht := smul_left_injective ℤ ha (show (i : ℤ) • a = (j : ℤ) • a from add_left_cancel hh)
  omega

variable {B : Block d W}

structure Peak (B : Block d W) (a : F.P) : Prop where
  root : a ∈ d.roots
  short : B.short a
  bound : ∀ b ∈ d.roots, B.short b → d.height b ≤ d.height a

theorem peak (B : Block d W) : ∃ a, Peak B a := by
  classical
  obtain ⟨b,hb,h⟩ := B.witness
  let S := d.roots.filter B.short
  have he : b ∈ S := Finset.mem_filter.mpr ⟨d.component_subset _ _ hb,.inl hb,h⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S d.height ⟨b,he⟩
  obtain ⟨hr,hm⟩ := Finset.mem_filter.mp ha
  exact ⟨_,hr,hm,fun _ hu hv => hmax _ (Finset.mem_filter.mpr ⟨hu,hv⟩)⟩

theorem Peak.heights (h : Peak B a) {v : G.lie} (hv : v ∈ B.core)
    (hw : F.T.Weight b v) (hn : v ≠ 0) :
    -(d.height a) ≤ d.height b ∧ d.height b ≤ d.height a := by
  have hp := B.rank.1.positive _ h.root
  by_cases hz : b = 0
  · rw [hz,show d.height 0 = 0 from zero_pair _]
    omega
  have hs := B.core_support hv hw hn hz
  rcases (d.mem_signedRoots b).mp (B.signed hs.1) with hu|hu
  · have hv' := B.rank.1.positive _ hu
    exact ⟨by omega,h.bound _ hu hs⟩
  have hv' := B.rank.1.positive _ hu
  have hm := h.bound _ hu (B.short_neg hs)
  rw [show d.height (-b) = -d.height b from neg_pair _ _] at hv' hm
  omega

theorem Peak.fixed (h : Peak B a) {v : G.lie} (hv : v ∈ B.core)
    (hw : F.T.Weight b v) (q : F.Parameter c)
    (he : (d.height b = d.height a ∧ 0 < d.height c) ∨
      (d.height b = -(d.height a) ∧ d.height c < 0)) (u : K) :
    localAd (q.u u) v = v := by
  have hn : c ≠ 0 := by
    intro hc
    rw [hc,show d.height 0 = 0 from zero_pair _] at he
    omega
  apply q.fixed_of_terms
  intro i hi
  by_contra hne
  have h₁ := h.heights (B.core_stable.term d hn q hv hw i) (q.term_weight hw i) hne
  have ht : d.height (b + (i : ℤ) • c) = d.height b + ↑i * d.height c := by
    rw [d.height_add]; exact congrArg (_ + ·) (smul_pair _ _ _)
  rcases he with he|he <;> nlinarith

theorem Peak.proj (h : Peak B a) {v : G.lie} (hv : v ∈ B.core)
    (q : F.Parameter c)
    (he : (d.height b = -(d.height a) ∧ 0 < d.height c) ∨
      (d.height b = d.height a ∧ d.height c < 0)) (u : K) :
    d.weightProj b (localAd (q.u u) v) = d.weightProj b v := by
  rw [← d.adSplit.sum_proj v,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let y := d.weightProj i v
  have hmem : y ∈ B.core :=
    d.adSplit.proj_mem (S := B.core) (fun g _ _ ht => B.core_stable g ht) hv i
  change d.weightProj b (localAd (q.u u) y) = d.weightProj b y
  by_cases hy : y = 0
  · rw [hy,map_zero]
  have hw : F.T.Weight i y := d.weightProj_weight _ _
  have hb := h.heights hmem hw hy
  obtain ⟨N,hN,hq⟩ := q.expansion y
  rw [hq,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)),
    q.term_zero,pow_zero,one_smul]
  intro j _ hj
  rw [map_smul,d.weightProj_other _ (q.term_weight hw j),smul_zero]
  intro hh
  have ht : d.height b = d.height i + ↑j * d.height c := by
    rw [hh,d.height_add]; exact congrArg (_ + ·) (smul_pair _ _ _)
  have hj' : 0 < (j : ℤ) := by omega
  rcases he with he|he <;> nlinarith

end
end PhaseTwo.Span
