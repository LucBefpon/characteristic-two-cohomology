import PhaseTwo.ManuscriptLateRadicalShift

/-! # Theorem 12.6, the radical after arbitrary conjugation -/
namespace PhaseTwo.ManuscriptLate.Metric.Frame
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions
open PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 770000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a : F.P} {x : G.lie} (M : Frame d)

theorem contains_ad (g : G.Point K) : M.Contains (M.B.ker.comap (localAd g)) := by
  let W (u : G.Point K) := M.B.ker.comap (localAd u)
  have hc (u v : G.Point K) : W (u*v) = (W u).comap (localAd v) := by
    ext z
    change localAd (u*v) z ∈ M.B.ker ↔ localAd u (localAd v z) ∈ M.B.ker
    rw [localAd_mul]
  suffices h : M.Contains (W (g⁻¹)⁻¹) by rwa [inv_inv] at h
  apply by_simple M.red M.p (fun u => M.Contains (W u⁻¹))
  · rw [inv_one]
    constructor
    · intro b z hb hq hz
      change M.B (localAd 1 z) = 0
      rw [localAd_one]
      exact LinearMap.ext (M.quiet_root hb hq hz)
    intro i hi
    change M.B (localAd 1 (rootAt M.p i).corootTangent) = 0
    rw [localAd_one]
    exact LinearMap.ext (M.quiet_node_tangent hi)
  · intro t u hu
    rw [mul_inv_rev,hc,← map_inv]
    constructor
    · intro b z hb hq hz
      rw [Submodule.mem_comap,hz]
      exact Submodule.smul_mem _ _ (hu.1 hb hq hz)
    intro i hi
    rw [Submodule.mem_comap,F.T.tangent_weight_zero (rootAt M.p i).coroot_mem,
      character_zero,Units.val_one,one_smul]
    exact hu.2 i hi
  intro i t u hu
  rw [mul_inv_rev,Parameter.involution,hc,mul_inv_rev,Parameter.involution,hc]
  have ha := node_root i
  have hv := (d.mem_signedRoots _).mpr (.inl ha)
  constructor
  · apply M.shift hu hv (rootAt M.p i).plus (M.lines.plus_nonzero ha)
    intro z hq hz
    obtain ⟨c,rfl⟩ := M.lines.minus _ ha _ hz
    rw [G.model.ad_symm,map_smul,G.model.ad_symm,rootAt,Root.coroot_bracket _ ha]
    exact Submodule.smul_mem _ _ (hu.2 i (quiet_node hq))
  apply M.shift hu (signed_neg hv) (rootAt M.p i).minus (M.lines.minus_nonzero ha)
  intro z hq hz
  rw [neg_neg] at hz
  obtain ⟨c,rfl⟩ := M.lines.plus _ ha _ hz
  rw [G.model.ad_symm,map_smul,rootAt,Root.coroot_bracket _ ha]
  exact Submodule.smul_mem _ _ (hu.2 i (quiet_node (by simpa only [neg_neg] using hq.neg)))

theorem quiet_ad (g : G.Point K) (ha : a ≠ 0) (hq : Quiet d a) (hx : F.T.Weight a x)
    (y : G.lie) : M.B (localAd g x) y = 0 := by
  have he : M.B (localAd g x) = 0 := (M.contains_ad g).1 ha hq hx
  rw [he,LinearMap.zero_apply]

end
end PhaseTwo.ManuscriptLate.Metric.Frame
