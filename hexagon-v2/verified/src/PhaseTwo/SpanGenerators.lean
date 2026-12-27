import PhaseTwo.SpanReduce

/-! # Generating the active part while isolating the directions fixed by the orbit -/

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


variable {p : d.RootGroups} {H : Subgroup (G.Point K)}

def ContainsSupported (p : d.RootGroups) (W : Submodule K G.lie)
    (H : Subgroup (G.Point K)) : Prop :=
  ∀ a (ha : a ∈ d.roots), a ∈ simpleRoots d.roots → Supported d W a →
    ∀ t, (p.root a ha).plus.u t ∈ H ∧ (p.root a ha).minus.u t ∈ H

open CharTwo.Extension.Rigidity

theorem ContainsSupported.lines (h : ContainsSupported p W H) (red : G.Reductive)
    (hs : Stable G W) (hp : p.RootSpaces) (ha : a ∈ d.roots) (hm : Active F W a) :
    (∀ q : F.Parameter a, ∀ t, q.u t ∈ H) ∧ (∀ q : F.Parameter (-a), ∀ t, q.u t ∈ H) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  suffices step : ∀ (m : ℕ) {b}, b ∈ d.roots → d.height b ≤ m → Active F W b →
      ((∀ q : F.Parameter b, ∀ t, q.u t ∈ H) ∧
        (∀ q : F.Parameter (-b), ∀ t, q.u t ∈ H)) from
    step (d.height a).toNat ha (by omega) hm
  intro m
  induction m with
  | zero =>
    intro b hb hn
    have := rank.support.positive _ hb
    omega
  | succ m ih =>
    intro b hb hn hu
    by_cases he : b ∈ simpleRoots d.roots
    · have hc : Supported d W b := ⟨b,hb,hu,by rw [(d.reflection _ hb).1]; decide⟩
      have hr := (d.mem_signedRoots _).mpr (.inl hb)
      constructor
      · intro q t
        obtain ⟨c,hc'⟩ := Parameter.unique_up_to_scale rank.support hd rank hr q
          (p.root b hb).plus (hp.plus_nonzero hb)
        rw [hc']
        exact (h _ hb he hc _).1
      intro q t
      obtain ⟨c,hc'⟩ := Parameter.unique_up_to_scale rank.support hd rank (signed_neg hr) q
        (p.root b hb).minus (hp.minus_nonzero hb)
      rw [hc']
      exact (h _ hb he hc _).2
    obtain ⟨c,hc,hr,hl⟩ := LeviCheck.Position.shorter rank.support hd hb he
    have hc' := (mem_simpleRoots.mp hc).1
    let r := p.root c hc'
    have hs' : Supported d W c := by
      refine ⟨b,hb,hu,fun hz => ?_⟩
      rw [d.reflection_apply,hz,zero_smul,sub_zero] at hl
      exact lt_irrefl _ hl
    have hx : r.n ∈ H := by
      rw [r.representative]
      obtain ⟨h₁,h₂⟩ := h _ hc' hc hs' 1
      exact H.mul_mem (H.mul_mem h₁ h₂) h₁
    have hk := ih hr (by omega) (((moved_reflect hc' b).active hs).mp hu)
    have move {u v : F.P} (he : d.rootReflection c u = v)
        (h' : ∀ q : F.Parameter v, ∀ t, q.u t ∈ H) (q : F.Parameter u) (t : K) :
        q.u t ∈ H := by
      let q' := Parameter.conjBy q r.n _ r.implements (Root.n_sq r) he
      have hy := H.mul_mem (H.mul_mem hx (h' q' t)) hx
      change r.n * (r.n * q.u t * r.n) * r.n ∈ H at hy
      rwa [← mul_assoc,← mul_assoc,Root.n_sq r,one_mul,mul_assoc,Root.n_sq r,mul_one] at hy
    exact ⟨move rfl hk.1,move (map_neg _ b) hk.2⟩

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem unsupported_pair (hs : Stable G W) (_hb : b ∈ d.roots)
    (h : ¬ Supported d W b) {a} (ha : a ∈ d.signedRoots) (hm : Active F W a) :
    Lattice.pair a (d.coroot b) = 0 := by
  by_contra hn
  rcases (d.mem_signedRoots _).mp ha with hu|hu
  · exact h ⟨a,hu,hm,hn⟩
  exact h ⟨-a,hu,(Active.neg_iff hs hu).mp (by rw [neg_neg]; exact hm),
    by rw [neg_pair]; exact neg_ne_zero.mpr hn⟩

theorem unsupported_fixed (red : G.Reductive) (hs : Stable G W) (hb : b ∈ d.roots)
    (h : ¬ Supported d W b) (ha : a = b ∨ a = -b) (q : F.Parameter a)
    (t : K) {v : G.lie} (hv : v ∈ W) : localAd (q.u t) v = v := by
  let := red.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have eqz (c : F.P) {u : G.lie} (hu : u ∈ W) (hw : F.T.Weight c u) (hne : u ≠ 0) :
      Lattice.pair c (d.coroot b) = 0 := by
    by_cases hc : c = 0
    · rw [hc,zero_pair]
    exact unsupported_pair hs hb h ((d.mem_signedRoots _).mpr
      (rank.support _ hc _ hne hw)) ⟨u,hu,hne,hw⟩
  have hn : a ≠ 0 := by
    rcases ha with rfl|rfl
    · exact ((d.positive _).mp hb).1
    exact neg_ne_zero.mpr ((d.positive _).mp hb).1
  rw [← d.adSplit.sum_proj v,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hw := d.weightProj_weight c v
  have hu := d.adSplit.proj_mem (S := W) (fun t _ _ ht => hs t ht) hv c
  by_cases hz : d.adSplit.proj c v = 0
  · rw [hz,map_zero]
  have he := eqz c hu hw hz
  apply q.fixed_of_terms
  intro i hi
  by_contra hne
  have h' := eqz _ (hs.term d hn q hu hw i) (q.term_weight hw i) hne
  rw [add_pair,smul_pair,he,zero_add] at h'
  rcases ha with ha|ha
  · rw [ha,(d.reflection _ hb).1] at h'
    omega
  rw [ha,neg_pair,(d.reflection _ hb).1] at h'
  omega

end
end PhaseTwo.Span
