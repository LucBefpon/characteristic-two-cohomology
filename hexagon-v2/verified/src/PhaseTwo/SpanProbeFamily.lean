import PhaseTwo.SpanAnchor

/-! # Translating the rank-one shear by conjugation -/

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


variable {B : Block d W} (D : LineData B)

def LineData.U (i : G.Point K) := localAd i D.e
def LineData.L (i : G.Point K) := D.φ.comp (localAd i⁻¹)

theorem LineData.U_mem (i : G.Point K) : D.U i ∈ B.core := B.core_stable _ D.e_core

theorem LineData.symmetric (i j : G.Point K) : D.L i (D.U j) = D.L j (D.U i) := by
  simp only [LineData.U,LineData.L,LinearMap.comp_apply,← localAd_mul]
  rw [D.symm,mul_inv_rev,inv_inv]

theorem LineData.φ_ad {v : G.lie} (hv : v ∈ B.core) : D.φ (G.model.ad D.e v) = 0 := by
  have hm : d.weightProj (-D.a + -D.a) v ∈ B.core :=
    d.adSplit.proj_mem (S := B.core) (fun t _ _ ht => B.core_stable t ht) hv _
  have he : d.weightProj (-D.a + -D.a) v = 0 := by
    by_contra hn
    have ht := D.peak.heights hm (d.weightProj_weight _ _) hn
    have hp := B.rank.1.positive _ D.peak.root
    rw [d.height_add,show d.height (-D.a) = -(d.height D.a) from neg_pair _ _] at ht
    omega
  rw [LineData.φ,LinearMap.comp_apply,show -D.a = D.a + (-D.a + -D.a) by abel,
    d.weightProj_ad D.e_weight,he,map_zero,map_zero]

theorem LineData.L_ad (i j k : G.Point K) (v : G.lie) :
    D.L (k*j) (G.model.ad v (D.U (k*i))) =
      D.L j (G.model.ad (localAd k⁻¹ v) (D.U i)) := by
  simp only [LineData.U,LineData.L,LinearMap.comp_apply,mul_inv_rev,localAd_mul]
  rw [← AffineGroup.localAd_ad,← localAd_mul k⁻¹,inv_mul_cancel,localAd_one]

theorem LineData.diagonal (i : G.Point K) {v : G.lie} (hv : v ∈ B.core) :
    D.L i (G.model.ad v (D.U i)) = 0 := by
  rw [LineData.L,LinearMap.comp_apply,← AffineGroup.localAd_ad,LineData.U,← localAd_mul,
    inv_mul_cancel,localAd_one,G.model.ad_symm]
  exact D.φ_ad (B.core_stable _ hv)

theorem LineData.origin (i : G.Point K) :
    D.L i (D.U i) = 0 := by
  rw [LineData.L,LinearMap.comp_apply,LineData.U,← localAd_mul,inv_mul_cancel,localAd_one]
  exact D.φ_e

theorem LineData.translate (g i : G.Point K) (t : K) :
    localAd (g*D.r.plus.u t*g⁻¹) (D.U i) - D.U i =
      G.model.ad (t • D.U g) (D.U i) + D.L i (t • D.U g) • (t • D.U g) := by
  rw [localAd_mul,localAd_mul,D.shear (B.core_stable _ (D.U_mem i)),map_add,map_add,
    map_smul,map_smul,map_smul,← AffineGroup.localAd_ad,← localAd_mul g g⁻¹,mul_inv_cancel,
    localAd_one,add_assoc,add_sub_cancel_left,map_smul,G.model.ad_symm (t • D.U g),map_smul,G.model.ad_symm (D.U i),D.symmetric]
  rw [smul_eq_mul,smul_smul,smul_smul,pow_two,mul_right_comm t t]
  rfl

def Block.quiet (B : Block d W) : Subgroup (G.Point K) where
  carrier := {g | ∀ v ∈ B.core, localAd g v = v}
  one_mem' := fun v _ => localAd_one v
  mul_mem' := fun hg hh v hv => by rw [localAd_mul,hh v hv,hg v hv]
  inv_mem' := by
    intro g hg v hv
    rw [← hg v hv,← localAd_mul,inv_mul_cancel,localAd_one,hg v hv]

theorem Block.away (B : Block d W) : Away B B.quiet := by
  constructor
  · intro g hg t v hv
    rw [localAd_mul,localAd_mul,hg _ (B.core_stable _ hv),← localAd_mul,mul_inv_cancel,
      localAd_one]
  intro c hc ho r v hv
  have h := (d.mem_signedRoots _).mpr (.inl hc)
  have hn : ¬ B.inside (-c) := fun hh => ho (by simpa only [neg_neg] using B.neg hh)
  rw [r.representative,localAd_mul,localAd_mul,hv.2 c h ho,hv.2 _ (signed_neg h) hn,hv.2 c h ho]

end
end PhaseTwo.Span
