import PhaseTwo.SpanRefinement

/-! # A torus direction recognizing the short roots when their coroots vanish -/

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


variable {B : Block d W} {D : LineData B}

structure OddDirection (B : Block d W) (v : G.lie) : Prop where
  toral : v ∈ subgroupLie F.T.τ.range
  on : ∀ a, B.short a → F.T.dChar a v = 1
  off : ∀ a ∈ d.signedRoots, ¬ B.short a → F.T.dChar a v = 0

theorem LineData.even_short (D : LineData B) (hz : D.h = 0) (ha : B.short a) (b : F.P) :
    2 ∣ Lattice.pair b (signedCoroot d a) := by
  obtain ⟨w,hw,he⟩ := B.short_move ha D.peak.short
  have h : Lattice.pair (w b) (d.coroot D.a) = Lattice.pair b (signedCoroot d a) := by
    rw [← signedCoroot_of_mem_roots d D.peak.root,← he]
    apply mul_right_cancel₀ (signedRoot_metric_pos (B.signed ha.1)).ne'
    rw [metric_pair_signed B.sign (B.signed ha.1),← weyl_metric hw a a,
      metric_pair_signed B.sign (B.signed (B.short_weyl hw ha).1),weyl_metric hw]
  have hh := D.r.coroot_pair (w b)
  change F.T.dChar (w b) D.h = _ at hh
  rw [hz,map_zero,h,eq_comm,CharP.intCast_eq_zero_iff] at hh
  simpa only [Nat.cast_ofNat] using hh

theorem LineData.short_parity (D : LineData B) (hz : D.h = 0) (ha : B.short a) :
    ∃ χ : F.P →+ K, ∀ b, χ b = ((Lattice.pair b (signedCoroot d a) / 2 : ℤ) : K) := by
  refine ⟨⟨⟨fun b => ((Lattice.pair b (signedCoroot d a) / 2 : ℤ) : K),?_⟩,?_⟩,fun _ => rfl⟩
  · rw [zero_pair]; simp
  intro b c
  have h := D.even_short hz ha b
  dsimp only
  rw [add_pair,← Int.cast_add]
  exact congrArg (Int.cast (R := K)) (by omega)

theorem LineData.odd_direction (D : LineData B) (h : B.sparse) (hz : D.h = 0) :
    ∃ v, OddDirection B v := by
  classical
  let S := d.roots.filter B.short
  choose χ hχ using fun i : S => D.short_parity hz (Finset.mem_filter.mp i.property).2
  obtain ⟨v,ht,hv⟩ := F.T.realizes_tangent (∑ i : S, χ i)
  have H (a : F.P) : F.T.dChar a v =
      ∑ i : S, ((Lattice.pair a (signedCoroot d i.val) / 2 : ℤ) : K) := by
    rw [hv]
    change (AddMonoidHom.eval a) (∑ i : S, χ i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hχ i a
  have H₁ (a : F.P) (ha : a ∈ d.roots) (hb : B.short a) : F.T.dChar a v = 1 := by
    let i : S := ⟨a,Finset.mem_filter.mpr ⟨ha,hb⟩⟩
    rw [H,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · change ((Lattice.pair a (signedCoroot d a) / 2 : ℤ) : K) = 1
      rw [pair_signedCoroot_self B.sign (B.signed hb.1),show (2 : ℤ)/2 = 1 by decide,Int.cast_one]
    intro j _ hj
    obtain ⟨hr,hj'⟩ := Finset.mem_filter.mp j.property
    have he := metric_pair_signed B.sign (B.signed hj'.1) a
    have hn : a ≠ j.val := fun e => hj (Subtype.ext e.symm)
    have hn' : a ≠ -j.val := fun e => B.sign.asymmetric hr (e ▸ ha)
    rw [h hb hj' hn hn',mul_zero] at he
    rw [(mul_eq_zero.mp he).resolve_right (signedRoot_metric_pos (B.signed hj'.1)).ne']
    simp
  have H₂ (a : F.P) (ha : B.short a) : F.T.dChar a v = 1 := by
    rcases (d.mem_signedRoots a).mp (B.signed ha.1) with hr|hr
    · exact H₁ _ hr ha
    simpa only [F.T.dChar_neg ht,CharTwo.neg_eq] using H₁ _ hr (B.short_neg ha)
  refine ⟨v,ht,H₂,fun a ha hm => ?_⟩
  by_cases hi : B.inside a
  · obtain ⟨b,hb,hc,_⟩ := B.adjacent ⟨hi,fun hx => hm ⟨hi,hx⟩⟩
    have hp := H₂ _ hc
    rw [F.T.dChar_add ht,H₂ _ hb] at hp
    exact add_eq_left.mp hp
  rw [H]
  apply Finset.sum_eq_zero
  intro i _
  have hs := (Finset.mem_filter.mp i.property).2
  have he := metric_pair_signed B.sign (B.signed hs.1) a
  rw [d.metric_symm a i.val,B.outside hs.1 ha hi,mul_zero] at he
  rw [(mul_eq_zero.mp he).resolve_right (signedRoot_metric_pos (B.signed hs.1)).ne']
  simp

end
end PhaseTwo.Span
