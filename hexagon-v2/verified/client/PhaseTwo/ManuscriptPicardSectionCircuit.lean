import PhaseTwo.ManuscriptPicardSectionSteps

/-!
# A circuit excludes every nonzero root

A surviving positive root yields another positive root of strictly larger
initial height by following the factors forward. After eliminating the
zero weight, the reverse circuit gives the same contradiction on negative
roots.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

structure Test (D : System d) (z : Fin F.rank → K) (f : G.lie →ₗ[K] K) : Prop where
  fixed : stage D z f (order F.rank) = f
  simple : ∀ (u : List (Fin F.rank)) i l, u ++ i :: l = order F.rank →
    ¬ Seen F (stage D z f u) (D.α i)

variable [Infinite K] [Algebra.FiniteType K A]

theorem forward (g : Geometry d) (t : Test D z f) (h : u ++ l = order F.rank)
    (ha : a ∈ d.roots) (hs : Seen F (stage D z f u) a) :
    ∃ b ∈ d.roots, Seen F f b ∧ gauge D u a ≤ gauge D (order F.rank) b := by
  induction l generalizing a u with
  | nil =>
    rw [List.append_nil] at h
    rw [h,t.fixed] at hs
    exact ⟨_,ha,hs,by rw [h]⟩
  | cons i l ih =>
    obtain ⟨b,hb,hv,hg⟩ := step_forward g h ha hs (t.simple _ _ _ h)
    obtain ⟨c,hc,hw,hg'⟩ := ih (u := u ++ [i]) (by simpa only [List.append_assoc,
      List.singleton_append]) hb hv
    exact ⟨c,hc,hw,hg.trans hg'⟩

theorem backward (t : Test D z f) (h : u ++ l = order F.rank) (hs : Seen F f a) :
    ∃ b, Seen F (stage D z f u) b ∧ gauge D (order F.rank) a ≤ gauge D u b := by
  induction l generalizing u with
  | nil =>
    rw [List.append_nil] at h
    exact ⟨a,by rw [h,t.fixed];exact hs,by rw [h]⟩
  | cons i l ih =>
    obtain ⟨b,hb,hg⟩ := ih (u := u ++ [i]) (by simpa only [List.append_assoc,
      List.singleton_append])
    obtain ⟨c,hc,hg'⟩ := step_backward h hb
    exact ⟨c,hc,hg.trans hg'⟩

theorem no_positive (g : Geometry d) (t : Test D z f) (ha : a ∈ d.roots) :
    ¬ Seen F f a := by
  intro hs
  let S := d.roots.filter (Seen F f)
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image S (gauge D [])
    (show S.Nonempty from ⟨a,Finset.mem_filter.mpr ⟨ha,hs⟩⟩)
  obtain ⟨hb,hs⟩ := Finset.mem_filter.mp hb
  obtain ⟨c,hc,ht,he⟩ := forward g t (u := []) (l := order F.rank) rfl hb
    (by rw [start];exact hs)
  have hh := hmax c (Finset.mem_filter.mpr ⟨hc,ht⟩)
  rw [gauge_wrap] at he
  have hc' : (0:ℚ) < d.height c := by exact_mod_cast (g.support.positive c hc)
  exact (sub_lt_self _ hc').not_ge (hh.trans he)

theorem positive_stage (g : Geometry d) (t : Test D z f) (h : u ++ l = order F.rank)
    (ha : a ∈ d.roots) : ¬ Seen F (stage D z f u) a := by
  intro hs
  obtain ⟨_,hb,hb',_⟩ := forward g t h ha hs
  exact no_positive g t hb hb'

theorem negative (g : Geometry d) (t : Test D z f) (h0 : ¬ Seen F f 0)
    (hs : Seen F f a) : -a ∈ d.roots :=
  (hs.signed g (by rintro rfl;exact h0 hs)).resolve_left (fun h => no_positive g t h hs)

theorem silent (g : Geometry d) (t : Test D z f) (h0 : ¬ Seen F f 0) : f = 0 := by
  have hn (a : F.P) : ¬ Seen F f a := by
    intro hs
    let S := d.signedRoots.filter (Seen F f)
    have hm {a : F.P} (ha : Seen F f a) : a ∈ S :=
      Finset.mem_filter.mpr ⟨(d.mem_signedRoots _).mpr (.inr (negative g t h0 ha)),ha⟩
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image S (gauge D [])
      (show S.Nonempty from ⟨a,hm hs⟩)
    have hb' := (Finset.mem_filter.mp hb).2
    obtain ⟨c,hc,he⟩ := backward t (u := []) (l := order F.rank) rfl hb'
    rw [start] at hc
    rw [gauge_wrap] at he
    have hh := g.support.positive _ (negative g t h0 hb')
    rw [height,neg_pair] at hh
    have hl : d.height b < 0 := neg_pos.mp hh
    have hb'' : (d.height b:ℚ) < 0 := by exact_mod_cast hl
    exact (lt_add_of_pos_right _ (neg_pos.mpr hb'')).not_ge
      (by rw [←sub_eq_add_neg];exact he.trans (hmax c (hm hc)))
  apply LinearMap.ext
  intro x
  obtain ⟨S,v,hv,rfl⟩ := ad_expansion F.T x
  rw [map_sum,LinearMap.zero_apply]
  exact Finset.sum_eq_zero (fun i hi => by_contra fun he => hn i ⟨v i,(hv i hi).1,he⟩)

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
