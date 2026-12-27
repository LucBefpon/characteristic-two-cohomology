import PhaseTwo.SpanFlatNull

/-! # Paired bases for the positive and negative long weight lines -/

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


open scoped Classical
variable {B : Block d W} {D : LongData B}

def Block.nodes (B : Block d W) := d.roots.filter B.long

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem Block.node_iff (B : Block d W) : a ∈ B.nodes ↔ a ∈ d.roots ∧ B.long a :=
  Finset.mem_filter

structure LongAxis (D : LongData B) (a : F.P) (i : G.Point K) : Prop where
  pos : F.T.Weight a (D.U i)
  neg : F.T.Weight (-a) (D.U (i*D.r.n))
  unit : D.L i (D.U (i*D.r.n)) = 1
  pos_proj : ∀ v, d.weightProj a v = D.L (i*D.r.n) v • D.U i
  neg_proj : ∀ v, d.weightProj (-a) v = D.L i v • D.U (i*D.r.n)

theorem projection_line (red : G.Reductive) (ha : a ≠ 0) {e : G.lie}
    (hw : F.T.Weight a e) {l : Module.Dual K G.lie} (he : l e = 1)
    (hl : ∀ v, l v = l (d.weightProj a v)) (v : G.lie) : d.weightProj a v = l v • e := by
  let := red.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hn : e ≠ 0 := fun h => one_ne_zero (he.symm.trans (by rw [h,map_zero]))
  obtain ⟨c,hc⟩ := rank.spans ha hw hn (d.weightProj_weight a v)
  rw [hl v,hc,map_smul,he,smul_eq_mul,mul_one]

theorem LongData.axis (D : LongData B) (ha : B.long a) : ∃ i, LongAxis D a i := by
  obtain ⟨w,hw,he⟩ := B.long_move ha D.peak.long
  obtain ⟨g,hg⟩ := d.reflections_normalize hw
  change F.Implements g w at hg
  have h₁ : F.T.Weight a (D.U g⁻¹) := transport_weight hw hg (a := a) (he.symm ▸ D.e_weight)
  have h₂ : F.T.Weight (-a) (D.U (g⁻¹*D.r.n)) := by
    rw [D.U_mul,LongData.U,D.flip]
    exact transport_weight hw hg (a := -a) (by rw [map_neg,he]; exact D.f_weight)
  have h₃ : D.L g⁻¹ (D.U (g⁻¹*D.r.n)) = 1 := by
    rw [D.U_mul,LongData.L,LinearMap.comp_apply,inv_inv,← localAd_mul,mul_inv_cancel,localAd_one,
      LongData.U,D.flip,D.φ_f]
  have hn := d.signedRoot_ne ⟨a,B.signed ha.1⟩
  refine ⟨g⁻¹,h₁,h₂,h₃,projection_line B.red hn h₁ ((D.symmetric _ _).trans h₃) ?_,
    projection_line B.red (neg_ne_zero.mpr hn) h₂ h₃ ?_⟩
  · intro v
    have hproj := transport_proj hw hg a
    rw [he] at hproj
    rw [D.L_mul,D.L_mul,LongData.L,D.r.inv,LinearMap.comp_apply,LinearMap.comp_apply,inv_inv,
      LongData.φ,LinearMap.comp_apply,LinearMap.comp_apply,D.proj,D.proj,
      hproj,hproj,d.weightProj_same (d.weightProj_weight _ _)]
  intro v
  rw [LongData.L,LinearMap.comp_apply,LinearMap.comp_apply,inv_inv,
    LongData.φ,LinearMap.comp_apply,LinearMap.comp_apply,← he,← map_neg,
    transport_proj hw hg,transport_proj hw hg,d.weightProj_same (d.weightProj_weight _ _)]

structure LongFrame (D : LongData B) where
  i : B.nodes → G.Point K
  axis : ∀ a, LongAxis D a.val (i a)

theorem long_frame (D : LongData B) : Nonempty (LongFrame D) := by
  choose i h using fun a : B.nodes => D.axis (B.node_iff.mp a.property).2
  exact ⟨⟨i,h⟩⟩

variable (M : LongFrame D)

def LongFrame.j (a : B.nodes) := M.i a * D.r.n

def LongFrame.proj (v : G.lie) :=
  ∑ a : B.nodes, (D.L (M.j a) v • D.U (M.i a) + D.L (M.i a) v • D.U (M.j a))

end
end PhaseTwo.Span
