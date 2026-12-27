import PhaseTwo.ManuscriptBoundRootPatch

/-! # Corollary 10.3, comparison of torus-fixed lines -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

variable [IsAlgClosed K] [Algebra.FiniteType K A] {l : ℕ}

theorem detecting (s : T.SelfCentralizing) (hc : G.Connected (H : Set (G.Point K)))
    (ht : T.τ.range ≤ H) : ∃ b, T.Detecting H b := by
  have he : T.central H = T.τ.range :=
    le_antisymm (toral_dense (T.central_connected H) (T.le_central ht)
      (fun _ hv => s _ (T.central_weight hv))) (T.le_central ht)
  obtain ⟨b,⟨u,hu⟩,hb⟩ := regular_test T
  refine ⟨b,fun z => ?_,?_⟩
  · rw [he]
    exact ⟨regular_patch s (hb u hu) hc ht hu,
      fun h _ hg => h _ (conjugatePatch_subset ht b hg)⟩
  intro x hx hn l S g hg hcomm y hy
  rw [he] at hx
  obtain ⟨t,rfl⟩ := hx
  let C := H ⊓ Subgroup.centralizer {T.τ t}
  have hle : ∀ y ∈ S.τ.range, (conjugate g).point y ∈ C := by
    intro y hy
    rw [conjugate_at]
    refine ⟨hg _ hy,Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ rfl
    exact hcomm _ hy
  have hl : T.τ.range ≤ C := by
    intro u hu
    refine ⟨ht hu,Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ rfl
    obtain ⟨v,rfl⟩ := hu
    rw [← map_mul,← map_mul,mul_comm]
  have hT : T.τ.range ≤ neutral C := subset_neutral hl T.connected_points T.τ.range.one_mem
  have hC : neutral C ≤ T.τ.range := by
    apply toral_dense (neutral_connected C) hT
    intro v hv
    apply s
    apply regular_fixed T (hb t hn)
    exact centralizer_ad (lie_mono inf_le_right (lie_mono (neutral_le C) hv)) (Set.mem_singleton _)
  rw [← conjugate_at]
  exact hC (S.connected_points.into_neutral (conjugate g) hle _ hy)

/- The two dense families now meet as in SymbolTorusConjugate. -/
theorem conjugacy (T : G.Torus r) (S : G.Torus l)
    (hH : G.Closed (H : Set (G.Point K))) (hc : G.Connected (H : Set (G.Point K)))
    (ht : T.τ.range ≤ H) (hs : S.τ.range ≤ H) (bt : T.SelfCentralizing) (bs : S.SelfCentralizing) :
    ∃ g ∈ H, ∀ x, x ∈ T.τ.range ↔ g⁻¹*x*g ∈ S.τ.range := by
  obtain ⟨b,hb⟩ := detecting bt hc ht
  obtain ⟨c,hc'⟩ := detecting bs hc hs
  have pb := conjugatePatch_parametrized hH (T.central_closed hH) b
  have pc := conjugatePatch_parametrized hH (S.central_closed hH) c
  obtain ⟨z,⟨u,hu,x,⟨hx,hx'⟩,rfl⟩,v,hv,y,⟨hy,hy'⟩,he⟩ :=
    pb.meet pc hc hb.dense hc'.dense
  let g := u*v⁻¹
  have hg : g ∈ H := H.mul_mem hu (H.inv_mem hv)
  have hxy : g⁻¹*x*g = y := by
    have h := congrArg (fun a => v*a*v⁻¹) he.symm
    simpa only [g,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using h
  have hyx : (g⁻¹)⁻¹*y*g⁻¹ = x := by
    rw [← hxy,inv_inv]
    simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]
  refine ⟨g,hg,fun z => ⟨hc'.includes ht hy hy' hx hg hxy z,fun hz => ?_⟩⟩
  have h := hb.includes hs hx hx' hy (H.inv_mem hg) hyx _ hz
  simpa only [inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using h

theorem adjust (hc : T.SelfCentralizing) : T.Adjust := by
  intro B hB ht g hg
  have hl : T.τ.range ≤ neutral B := subset_neutral ht T.connected_points T.τ.range.one_mem
  let S := T.moved g
  have hs : S.τ.range ≤ neutral B :=
    subset_neutral (T.moved_le g hg) S.connected_points S.τ.range.one_mem
  obtain ⟨h,hh,he⟩ := conjugacy S T (neutral_closed hB) (neutral_connected B) hs hl
    (hc.moved _) hc
  refine ⟨h,neutral_le _ hh,Subgroup.mem_normalizer_iff''.mpr fun x => ?_⟩
  rw [T.moved_mem g x,he,mul_inv_rev]
  simp only [mul_assoc]

end
end PhaseTwo.ManuscriptBound
