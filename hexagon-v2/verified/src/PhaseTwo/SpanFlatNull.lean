import PhaseTwo.SpanLongData

/-! # The toral radical of the long-root pairing -/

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


variable {B : Block d W}

theorem Block.flat_even (hf : B.flat) (ha : B.long a) (hb : b ∈ d.signedRoots) :
    Even (Lattice.pair a (signedCoroot d b)) := by
  have he := metric_pair_signed B.sign hb a
  by_cases hi : B.inside b
  · by_cases h : Active F W b
    · rw [B.mixed_pair ⟨hi,h⟩ ha]
      exact even_two_mul _
    by_cases hp : a = b
    · rw [hp,pair_signedCoroot_self B.sign hb]
      exact ⟨1,rfl⟩
    by_cases hm : a = -b
    · rw [hm,neg_pair,pair_signedCoroot_self B.sign hb]
      exact ⟨-1,rfl⟩
    rw [hf ha ⟨hi,h⟩ hp hm,mul_zero] at he
    rw [(mul_eq_zero.mp he).resolve_right (signedRoot_metric_pos hb).ne']
    exact ⟨0,by simp⟩
  rw [B.outside ha.1 hb hi,mul_zero] at he
  rw [(mul_eq_zero.mp he).resolve_right (signedRoot_metric_pos hb).ne']
  exact ⟨0,by simp⟩

theorem Block.toral_flat (hf : B.flat) (ha : B.long a) {v : G.lie}
    (hv : v ∈ involutionTangent G) (ht : v ∈ subgroupLie F.T.τ.range) : F.T.dChar a v = 0 := by
  apply EvenWeight.undominated (d := d) _ B.red hv ht
  intro i
  have he := B.flat_even hf ha ((d.mem_signedRoots _).mpr (.inl (node_root i)))
  rwa [signedCoroot_of_mem_roots d (node_root i)] at he

theorem Block.displaced (hf : B.flat) {v : G.lie} (hv : v ∈ involutionTangent G)
    (ht : v ∈ subgroupLie F.T.τ.range) (hm : v ∈ B.total) (g : G.Point K) :
    localAd g v - v ∈ W := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  apply by_simple B.red (rank.rootGroups hd) (fun g => localAd g v - v ∈ W) _ _ _ g
  · rw [localAd_one,sub_self]; exact W.zero_mem
  · intro t y hy
    have he : localAd (F.T.τ t) v = v := by
      rw [F.T.tangent_weight_zero ht,character_zero,Units.val_one,one_smul]
    simpa only [localAd_mul,map_sub,he] using B.stable (F.T.τ t) hy
  intro i t y hy
  have step {a} (ha : a ∈ d.signedRoots) (q : F.Parameter a) :
      localAd (q.u t*y) v - v ∈ W := by
    rw [localAd_mul,← sub_add_sub_cancel _ (localAd (q.u t) v) v,← map_sub]
    apply W.add_mem (B.stable _ hy)
    by_cases hi : B.inside a
    · rw [torus_shift B.rank.1 B.rank.2 ha q t ht,add_sub_cancel_left]
      by_cases hu : Active F W a
      · exact W.smul_mem _ (W.smul_mem _ (hu.mem B.red d
          (d.signedRoot_ne ⟨a,ha⟩) q.vector_weight))
      rw [B.toral_flat hf ⟨hi,hu⟩ hv ht,zero_smul,smul_zero]
      exact W.zero_mem
    rw [hm a ha hi q,sub_self]
    exact W.zero_mem
  have hi := (d.mem_signedRoots _).mpr (.inl (node_root i))
  exact ⟨step hi _,step (signed_neg hi) _⟩

variable (D : LongData B)

theorem LongData.kills (i : G.Point K) {v : G.lie} (hv : v ∈ W) : D.L i v = 0 := by
  have h := d.adSplit.proj_mem (S := W) (fun t _ _ ht => B.stable t ht)
    (B.stable i⁻¹ hv) (-D.a)
  have hz : d.weightProj (-D.a) (localAd i⁻¹ v) = 0 := by
    by_contra hn
    exact (B.long_neg D.peak.long).2 ⟨_,h,hn,d.weightProj_weight _ _⟩
  rw [LongData.L,LinearMap.comp_apply,LongData.φ,LinearMap.comp_apply,hz,map_zero]

theorem LongData.torus (hf : B.flat) {v : G.lie} (hv : v ∈ involutionTangent G)
    (ht : v ∈ subgroupLie F.T.τ.range) (hm : v ∈ B.total) (i : G.Point K) :
    D.L i v = 0 := by
  have he := D.kills 1 (B.displaced hf hv ht hm i⁻¹)
  rw [LongData.L,LinearMap.comp_apply,inv_one,localAd_one,map_sub,sub_eq_zero] at he
  rw [LongData.L,LinearMap.comp_apply,he,LongData.φ,LinearMap.comp_apply,
    d.weightProj_other (neg_ne_zero.mpr ((d.positive _).mp D.peak.root).1)
      (F.T.tangent_weight_zero ht),map_zero]

theorem LongData.null (g : G.Point K) : D.U g ∈ involutionTangent G := by
  have h := (B.signed D.peak.long.1)
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  exact involution_stable _ _ (null_le B.red
    (Submodule.subset_span ((rank.spaces hd).signed_square h D.e_weight)))

end
end PhaseTwo.Span
