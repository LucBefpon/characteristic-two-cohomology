import PhaseTwo.SpanParity

/-! # The orbit of the odd toral direction and its affine translation law -/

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


variable {B : Block d W} {D : LineData B} {v : G.lie} {i : G.Point K}

theorem Axis.shift (hi : Axis D a i) (ha : B.short a) (hv : OddDirection B v) (t : K) :
    localAd (D.u i t) v = v + t • D.U i := by
  rw [LineData.u,localAd_mul,localAd_mul,torus_shift B.rank.1 B.rank.2
    (B.signed D.peak.short.1) _ _ (hi.toral _ hv.toral),
    ← F.T.tangent_ad (hi.toral _ hv.toral) D.r.plus.vector_weight,map_add,map_smul,
    ← AffineGroup.localAd_ad,← localAd_mul i i⁻¹,mul_inv_cancel,localAd_one]
  change v + t • G.model.ad v (D.U i) = _
  rw [F.T.tangent_ad hv.toral hi.pos,hv.on _ ha,one_smul]

theorem OddDirection.passive (hv : OddDirection B v) (ha : a ∈ d.signedRoots) (hn : ¬ B.short a)
    (q : F.Parameter a) (t : K) : localAd (q.u t) v = v := by
  rw [torus_shift B.rank.1 B.rank.2 ha q t hv.toral,hv.off _ ha hn,zero_smul,smul_zero,add_zero]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem OddDirection.torus (hv : OddDirection B v) (t : TorusPoints K F.rank) :
    localAd (F.T.τ t) v = v := by
  rw [F.T.tangent_weight_zero hv.toral,character_zero,Units.val_one,one_smul]

theorem OddDirection.translate (hv : OddDirection B v) (D : LineData B) (g : G.Point K) :
    localAd g v - v ∈ orbitSpan D.e := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  apply by_simple B.red (rank.rootGroups hd) (fun g => localAd g v - v ∈ orbitSpan D.e) _ _ _ g
  · rw [localAd_one,sub_self]
    exact Submodule.zero_mem _
  · intro t y hy
    rw [localAd_mul,← hv.torus t,← map_sub]
    rw [hv.torus]
    exact orbit_stable D.e _ hy
  intro j t y hy
  have hq {a} (ha : a ∈ d.signedRoots) (q : F.Parameter a) :
      localAd (q.u t * y) v - v ∈ orbitSpan D.e := by
    rw [localAd_mul,← sub_add_sub_cancel _ (localAd (q.u t) v) v,← map_sub]
    apply Submodule.add_mem _ (orbit_stable D.e _ hy)
    by_cases h : B.short a
    · obtain ⟨i,hi,c,hc⟩ := D.axis h q
      rw [hc]
      change localAd (D.u i (c*t)) v - v ∈ _
      rw [hi.shift h hv,add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    rw [hv.passive ha h,sub_self]
    exact Submodule.zero_mem _
  have hj := (d.mem_signedRoots _).mpr (.inl (node_root j))
  exact ⟨hq hj _,hq (signed_neg hj) _⟩

theorem OddDirection.refines (hv : OddDirection B v) (D : LineData B) :
    Refines D (fun g => D.L g v) := by
  constructor
  · rw [LineData.L,LinearMap.comp_apply,inv_one,localAd_one,LineData.φ,LinearMap.comp_apply,
      d.weightProj_other (neg_ne_zero.mpr ((d.positive _).mp D.peak.root).1)
        (F.T.tangent_weight_zero hv.toral),map_zero]
  · intro t g
    rw [D.L_mul,← map_inv,hv.torus]
  · intro a _ ha hn q t g
    rw [D.L_mul,q.involution,hv.passive ha hn]
  intro a ha i hi t g
  rw [D.L_mul,D.u_inv,hi.shift ha hv,map_add,map_smul,smul_eq_mul]

def Block.fixes (B : Block d W) (v : G.lie) : Subgroup (G.Point K) where
  carrier := {g | g ∈ B.quiet ∧ localAd g v = v}
  one_mem' := ⟨B.quiet.one_mem,localAd_one _⟩
  mul_mem' hg hh := ⟨B.quiet.mul_mem hg.1 hh.1,by rw [localAd_mul,hh.2,hg.2]⟩
  inv_mem' := by
    intro g hg
    exact ⟨B.quiet.inv_mem hg.1,by rw [← hg.2,← localAd_mul,inv_mul_cancel,localAd_one,hg.2]⟩

theorem OddDirection.away (hv : OddDirection B v) : Away B (B.fixes v) := by
  constructor
  · intro g hg u
    refine ⟨B.away.normal g hg.1 u,?_⟩
    obtain ⟨D⟩ := line_data B
    have hx : orbitSpan D.e ≤ B.core := orbit_le.mpr D.U_mem
    have he := hg.1 _ (hx (hv.translate D u⁻¹))
    rw [map_sub,hg.2,sub_left_inj] at he
    rw [localAd_mul,localAd_mul,he,← localAd_mul,mul_inv_cancel,localAd_one]
  intro b hb ho r
  refine ⟨B.away.off _ hb ho r,?_⟩
  have h := (d.mem_signedRoots _).mpr (.inl hb)
  have hn : ¬ B.short (-b) := fun hh => ho (by simpa only [neg_neg] using B.neg hh.1)
  have hp : ¬ B.short b := fun hh => ho hh.1
  rw [r.representative,localAd_mul,localAd_mul,hv.passive h hp,hv.passive (signed_neg h) hn,
    hv.passive h hp]

end
end PhaseTwo.Span
