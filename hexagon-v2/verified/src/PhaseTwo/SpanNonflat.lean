import PhaseTwo.SpanOdd

/-! # Exclusion of the long tangent roots in all nonflat components -/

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


variable {B : Block d W} {D : LineData B} {n : G.Point K} {v : G.lie}

theorem OddDirection.general (hv : OddDirection B v) (h : B.sparse) (hz : D.h = 0)
    (g : G.Point K) (t : K) :
    localAd (D.u g t) v - v = (1+t*D.L g v) • t • D.U g := by
  have he := D.span_shear h 1 t (hv.translate D g⁻¹)
  rw [hz,smul_zero,smul_zero,add_zero,LineData.L,LinearMap.comp_apply,inv_one,localAd_one,
    map_sub D.φ,LineData.U,localAd_one,one_mul,mul_one,map_sub] at he
  have hp : D.φ v = 0 := by
    rw [LineData.φ,LinearMap.comp_apply,d.weightProj_other
      (neg_ne_zero.mpr ((d.positive _).mp D.peak.root).1) (F.T.tangent_weight_zero hv.toral),map_zero]
  rw [hp,sub_zero,torus_shift B.rank.1 B.rank.2 (B.signed D.peak.short.1)
    D.r.plus t hv.toral,hv.on _ D.peak.short,one_smul] at he
  rw [LineData.u,localAd_mul,localAd_mul,eq_add_of_sub_eq he,map_add,map_add,map_add,map_sub,
    map_smul,map_smul,map_smul,← localAd_mul,mul_inv_cancel,localAd_one,add_smul,one_smul,mul_smul,
    smul_comm (D.L g v) t,smul_smul t t,← pow_two]
  change v-localAd g v + t^2 • (D.L g v • D.U g) + (localAd g v + t • D.U g) - v = _
  abel

theorem Samples.killed (S : Samples D (B.fixes v) n) (h : B.sparse)
    (hz : D.h = 0) (hv : OddDirection B v) : S.vanishes := by
  apply S.vanishes_of_reads h ((hv.refines D).square h)
  intro i
  refine ⟨matrix v (D.L i),?_⟩
  change ρ n _ = _
  funext y
  rw [ρ_apply,matrix_eval,S.law,localAd_mul,(S.mem y).2]
  change D.L i (localAd (D.u (S.g y) (S.t y)) v - v) = _
  rw [hv.general h hz,map_smul,smul_eq_mul]
  rfl

variable {red : G.Reductive} (P : Packet red d x) (C : Block d (orbitSpan x.val))

include P in
theorem Packet.sparse (hn : ¬ C.flat) (h : C.sparse) :
    ∃ (D : LineData C) (H : Subgroup (G.Point K))
      (S : Samples D H (expPoint red x).val), S.vanishes := by
  obtain ⟨D⟩ := line_data C
  by_cases hz : D.h = 0
  · obtain ⟨v,hv⟩ := D.odd_direction h hz
    obtain ⟨S⟩ := samples P D hn hv.away (fun _ hk => hk.1)
    exact ⟨D,_,S,S.killed h hz hv⟩
  obtain ⟨S⟩ := samples P D hn C.away le_rfl
  exact ⟨D,_,S,S.survives h hz⟩

include P in
theorem Packet.nonflat (hn : ¬ C.flat) :
    ¬ Active F (groupTangent (expPoint red x).val) C.z := by
  by_cases h : C.sparse
  · obtain ⟨_,_,S,hs⟩ := P.sparse C hn h
    exact S.no_long hs C.z_long C.mixed.root
  exact P.nonsparse C hn h

end
end PhaseTwo.Span
