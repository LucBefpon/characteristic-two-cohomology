import PhaseTwo.SpanPreserve

/-! # A regular unit at the vertex recovers all products of short coordinates -/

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


variable {B : Block d W} {D : LineData B} {H : Subgroup (G.Point K)} {n : G.Point K}
variable (S : Samples D H n)

theorem Samples.shift (h : B.sparse) (i : G.Point K) (y : Tests G) :
    localAd (point n y) (D.U i) - D.U i = S.z i y • (D.h + S.X y) := by
  rw [S.expansion,G.model.ad_symm,Samples.X,map_smul,D.commutator h,smul_add,
    Samples.z,Samples.X,map_smul]
  simp only [smul_eq_mul,smul_smul]

theorem Samples.products (h : B.sparse) (i j : G.Point K) :
    ρ n (matrix (D.U i) (D.L j)) = S.z i * S.z j := by
  funext y
  rw [ρ_apply,matrix_eval,S.shift h,map_smul,map_add,D.L_h h,zero_add,smul_eq_mul,Pi.mul_apply]
  rfl

theorem Samples.piece (h : B.sparse) (ha : a ∈ d.roots) :
    (fun y => S.t y^2 * D.L (S.g y) (d.weightProj a (D.U (S.g y)))) ∈ (ρ n).range := by
  have he := ((d.positive _).mp ha).1
  by_cases hb : B.short a
  · let := B.red.domain
    obtain ⟨rank,_⟩ := root_structure K G B.red F d
    obtain ⟨i,hi,hn⟩ := D.input hb
    obtain ⟨j,hj⟩ := D.output hb
    refine ⟨(D.L j (D.U i))⁻¹ • matrix (D.U i) (D.L j),?_⟩
    change ρ n _ = _
    rw [map_smul,S.products h]
    funext y
    obtain ⟨c,hc⟩ := rank.spans he hi hn (d.weightProj_weight a (D.U (S.g y)))
    rw [Pi.smul_apply,Pi.mul_apply,Samples.z,Samples.z,Samples.X,map_smul,map_smul,D.symmetric i,
      hj.proj (D.U (S.g y)),hc,map_smul,map_smul]
    simp only [smul_eq_mul]
    field_simp [hj.ne hi hn]
  refine ⟨0,?_⟩
  change ρ n _ = _
  rw [map_zero]
  funext y
  have hw := d.weightProj_weight a (D.U (S.g y))
  have hm := d.adSplit.proj_mem (S := B.core) (fun t _ _ ht => B.core_stable t ht)
    (D.U_mem (S.g y)) a
  have hz : d.weightProj a (D.U (S.g y)) = 0 :=
    by_contra fun hn => hb (B.core_support hm hw hn he)
  rw [hz,map_zero,mul_zero,Pi.zero_apply]

theorem Samples.regular_Q (h : B.sparse) :
    (fun y => S.t y^2 * D.Q (S.g y)) ∈ (ρ n).range := by
  have he : (fun y => S.t y^2 * D.Q (S.g y)) =
      ∑ b ∈ d.roots, (fun y => S.t y^2 * D.L (S.g y) (d.weightProj b (D.U (S.g y)))) := by
    funext y
    simp only [LineData.Q,up,LinearMap.sum_apply,map_sum,Finset.mul_sum,Finset.sum_apply]
  rw [he]
  exact (ρ n).range.sum_mem fun _ hb => S.piece h hb

def Samples.reads (r : G.Point K → K) : Prop :=
  ∀ i, (fun y => (1 + S.t y*r (S.g y))*S.z i y) ∈ (ρ n).range

theorem Samples.vanishes_of_reads (h : B.sparse) {r : G.Point K → K}
    (hr : ∀ g, r g^2 = D.Q g) (he : S.reads r) : S.vanishes := by
  obtain ⟨a,ha⟩ := S.regular_Q h
  change ρ n a = _ at ha
  have hu : G.ε (1+a) ≠ 0 := by
    rw [← ρ_none n,map_add,map_one,ha,Pi.add_apply,S.zero,zero_pow (by decide : 2 ≠ 0),
      zero_mul,add_zero,Pi.one_apply]
    exact one_ne_zero
  intro v hv i j hm
  obtain ⟨b,hb⟩ := he i
  obtain ⟨c,hc⟩ := he j
  change ρ n b = _ at hb
  change ρ n c = _ at hc
  apply jet_product (u := b) (w := c) hv (matrix_zero _ _) hu
  · rw [← ρ_none n,hb]
    simp only [S.zero_z,mul_zero]
  · rw [← ρ_none n,hc]
    simp only [S.zero_z,mul_zero]
  rw [map_mul,map_mul,map_add,map_one,hb,hc,hm,ha]
  funext y
  rw [Pi.mul_apply,Pi.add_apply,Pi.one_apply,Pi.mul_apply,Pi.mul_apply,mul_mul_mul_comm
    (1 + S.t y * r (S.g y)),← pow_two,_root_.add_sq,show (2 : K) = 0 from by simp,zero_mul,zero_mul,add_zero,mul_pow,hr,one_pow]

end
end PhaseTwo.Span
