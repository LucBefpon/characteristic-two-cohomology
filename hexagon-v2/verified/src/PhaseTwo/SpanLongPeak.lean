import PhaseTwo.SpanTotal

/-! # A highest long root in the component -/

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


variable {B : Block d W} {c : F.P}

structure LongPeak (B : Block d W) (a : F.P) : Prop where
  root : a ∈ d.roots
  long : B.long a
  bound : ∀ b ∈ d.roots, B.inside b → d.height b ≤ d.height a

theorem Block.decompose (ha : B.short a) :
    ∃ b, B.long b ∧ B.long ((2 : ℤ) • a - b) ∧ Lattice.pair a (signedCoroot d b) = 1 := by
  obtain ⟨r,hr,he⟩ := B.touches_long ha
  obtain ⟨b,hb,h⟩ : ∃ b, B.long b ∧ Lattice.pair a (signedCoroot d b) = 1 := by
    rcases B.positive_touch ha hr he with h|h
    · refine ⟨_,hr,?_⟩
      apply mul_right_cancel₀ (signedRoot_metric_pos (B.signed hr.1)).ne'
      rw [metric_pair_signed B.sign (B.signed hr.1),h,← B.long_norm hr,B.short_norm ha,one_mul]
    refine ⟨_,B.long_neg hr,?_⟩
    apply mul_right_cancel₀ (signedRoot_metric_pos (B.signed (B.long_neg hr).1)).ne'
    rw [metric_pair_signed B.sign (B.signed (B.long_neg hr).1),metric_neg_right,h,neg_neg,
      ← B.long_norm (B.long_neg hr),B.short_norm ha,one_mul]
  have hk := B.long_neg (B.reflect_long (B.signed ha.1) hb)
  rw [signedReflection_apply,B.mixed_pair ha hb,h,mul_one,neg_sub] at hk
  exact ⟨_,hb,hk,h⟩

theorem long_peak (B : Block d W) : ∃ a, LongPeak B a := by
  classical
  let S := d.roots.filter B.long
  have he : S.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨B.mixed.root,B.z_long⟩⟩
  obtain ⟨a,ha,hh⟩ := Finset.exists_max_image S d.height he
  obtain ⟨hr,hl⟩ := Finset.mem_filter.mp ha
  have bound {b} (hb : B.long b) : d.height b ≤ d.height a := by
    rcases (d.mem_signedRoots _).mp (B.signed hb.1) with hb'|hb'
    · exact hh _ (Finset.mem_filter.mpr ⟨hb',hb⟩)
    have hp := B.rank.1.positive _ hr
    have hn := B.rank.1.positive _ hb'
    rw [show d.height (-b) = -d.height b from neg_pair _ _] at hn
    omega
  refine ⟨a,hr,hl,fun b _ hb => ?_⟩
  by_cases hm : Active F W b
  · obtain ⟨u,hu,hk,_⟩ := B.decompose ⟨hb,hm⟩
    have hx := bound hu
    have hy := bound hk
    have he : d.height ((2 : ℤ) • b - u) = 2 * d.height b - d.height u := by
      rw [height,sub_pair,smul_pair]; rfl
    omega
  exact bound ⟨hb,hm⟩

theorem LongPeak.heights (h : LongPeak B a) {v : G.lie} (hv : v ∈ B.total)
    (hw : F.T.Weight b v) (hn : v ≠ 0) :
    -(d.height a) ≤ d.height b ∧ d.height b ≤ d.height a := by
  have hp := B.rank.1.positive _ h.root
  by_cases hz : b = 0
  · rw [hz,show d.height 0 = 0 from zero_pair _]
    omega
  have hs := B.total_support hv hw hn hz
  rcases (d.mem_signedRoots b).mp (B.signed hs) with hu|hu
  · have hv' := B.rank.1.positive _ hu
    exact ⟨by omega,h.bound _ hu hs⟩
  have hv' := B.rank.1.positive _ hu
  have hm := h.bound _ hu (B.neg hs)
  rw [show d.height (-b) = -d.height b from neg_pair _ _] at hv' hm
  omega

theorem LongPeak.fixed (h : LongPeak B a) {v : G.lie} (hv : v ∈ B.total)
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
  have h₁ := h.heights (B.total_stable.term d hn q hv hw i) (q.term_weight hw i) hne
  have ht : d.height (b + (i : ℤ) • c) = d.height b + ↑i * d.height c := by
    rw [d.height_add]; exact congrArg (_ + ·) (smul_pair _ _ _)
  rcases he with he|he <;> nlinarith

theorem LongPeak.proj (h : LongPeak B a) {v : G.lie} (hv : v ∈ B.total)
    (q : F.Parameter c)
    (he : (d.height b = -(d.height a) ∧ 0 < d.height c) ∨
      (d.height b = d.height a ∧ d.height c < 0)) (u : K) :
    d.weightProj b (localAd (q.u u) v) = d.weightProj b v := by
  rw [← d.adSplit.sum_proj v,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let y := d.weightProj i v
  have hmem : y ∈ B.total :=
    d.adSplit.proj_mem (S := B.total) (fun g _ _ ht => B.total_stable g ht) hv i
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


variable (B : Block d W)

def Block.longSide (e : G.lie) (a : F.P) : Subgroup (G.Point K) where
  carrier := {g | localAd g e = e ∧ ∀ v ∈ B.total, d.weightProj a (localAd g v) = d.weightProj a v}
  one_mem' := ⟨localAd_one _,fun _ _ => by rw [localAd_one]⟩
  mul_mem' := by
    rintro u v ⟨hu,pu⟩ ⟨hv,pv⟩
    exact ⟨by rw [localAd_mul,hv,hu],fun x hx => by rw [localAd_mul,pu _ (B.total_stable v hx),pv _ hx]⟩
  inv_mem' := by
    rintro u ⟨hu,pu⟩
    constructor
    · simpa only [← localAd_mul,inv_mul_cancel,localAd_one] using
        (congrArg (localAd u⁻¹) hu).symm
    intro x hx
    simpa only [← localAd_mul,mul_inv_cancel,localAd_one] using
      (pu _ (B.total_stable u⁻¹ hx)).symm

variable {B}

theorem LongPeak.dense (h : LongPeak B a) {e f : G.lie}
    (he : F.T.Weight a e) (hf : F.T.Weight (-a) f) :
    G.AllDirections {g | ∃ u ∈ B.longSide e (-a), ∃ t, ∃ v ∈ B.longSide f a,
      u * F.T.τ t * v = g} := by
  apply triangular_dense B.red d
  · intro b hb q t
    have hp := B.rank.1.positive _ hb
    exact ⟨h.fixed (B.total_line h.long.1 he) he q (.inl ⟨rfl,hp⟩) t,
      fun _ hv => h.proj hv q (.inl ⟨neg_pair _ _,hp⟩) t⟩
  intro b hb q t
  have hn : d.height (-b) < 0 := by
    rw [show d.height (-b) = -d.height b from neg_pair _ _]
    exact neg_neg_of_pos (B.rank.1.positive _ hb)
  exact ⟨h.fixed (B.total_line (B.neg h.long.1) hf) hf q (.inr ⟨neg_pair _ _,hn⟩) t,
    fun _ hv => h.proj hv q (.inr ⟨rfl,hn⟩) t⟩

end
end PhaseTwo.Span
