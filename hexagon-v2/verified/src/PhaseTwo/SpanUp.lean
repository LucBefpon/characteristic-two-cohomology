import PhaseTwo.SpanMove

/-! # The positive projection on the short-root module -/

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


def up (d : F.Data) : Module.End K G.lie := ∑ b ∈ d.roots, d.weightProj b

theorem up_pos (ha : a ∈ d.roots) {v : G.lie} (hw : F.T.Weight a v) :
    up d v = v := by
  rw [up,LinearMap.sum_apply,Finset.sum_eq_single_of_mem a ha,d.weightProj_same hw]
  exact fun _ _ h => d.weightProj_other h hw

theorem up_not (ha : a ∉ d.roots) {v : G.lie} (hw : F.T.Weight a v) :
    up d v = 0 := by
  rw [up,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun b hb => d.weightProj_other (fun h : b = a => ha (h ▸ hb)) hw

theorem up_torus (d : F.Data) (t : TorusPoints K F.rank) (v : G.lie) :
    up d (localAd (F.T.τ t) v) = localAd (F.T.τ t) (up d v) := by
  rw [← d.adSplit.sum_proj v,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let y := d.weightProj b v
  change up d (localAd (F.T.τ t) y) = localAd (F.T.τ t) (up d y)
  have hw : F.T.Weight b y := d.weightProj_weight _ _
  rw [hw t,map_smul]
  by_cases hb : b ∈ d.roots
  · rw [up_pos hb hw,hw t]
  rw [up_not hb hw,map_zero,smul_zero]

theorem up_weight (d : F.Data) (v : G.lie) (ha : a ∈ d.roots) :
    d.weightProj a (up d v) = d.weightProj a v := by
  rw [up,LinearMap.sum_apply,map_sum,Finset.sum_eq_single_of_mem a ha,
    d.weightProj_same (d.weightProj_weight _ _)]
  exact fun _ _ he => d.weightProj_other (Ne.symm he) (d.weightProj_weight _ _)

theorem up_other (d : F.Data) (v : G.lie) (ha : a ∉ d.roots) :
    d.weightProj a (up d v) = 0 := by
  rw [up,LinearMap.sum_apply,map_sum]
  exact Finset.sum_eq_zero fun _ hb => d.weightProj_other (fun h => ha (h.symm ▸ hb))
    (d.weightProj_weight _ _)

theorem up_mem (d : F.Data) (hs : Stable G W) {v : G.lie} (hv : v ∈ W) : up d v ∈ W := by
  rw [up,LinearMap.sum_apply]
  exact W.sum_mem fun a _ => d.adSplit.proj_mem (S := W) (fun t _ _ ht => hs t ht) hv a

variable {B : Block d W} (D : LineData B)

theorem LineData.span_shear (h : B.sparse) (i : G.Point K) (t : K) {v : G.lie}
    (hv : v ∈ orbitSpan D.e) :
    localAd (i*D.r.plus.u t*i⁻¹) v =
      v + t • (D.L i v • D.h) + t^2 • (D.L i v • D.U i) := by
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨j,rfl⟩ := hx
    exact D.pure_shear h i j t
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,hx,hy,map_add,add_smul,add_smul,smul_add,smul_add (t^2)]
    abel
  | smul c x _ hx =>
    rw [map_smul,hx,map_smul,smul_eq_mul,mul_smul,mul_smul,smul_comm t c,smul_comm (t^2) c,
      smul_add,smul_add]

theorem LineData.up_h : up d D.h = 0 :=
  up_not (fun h => ((d.positive _).mp h).1 rfl) (F.T.tangent_weight_zero D.h_mem)

theorem LineData.L_h (h : B.sparse) (g : G.Point K) : D.L g D.h = 0 := by
  rw [LineData.L,LinearMap.comp_apply,D.h_fixed h,LineData.φ,LinearMap.comp_apply,
    d.weightProj_other (neg_ne_zero.mpr ((d.positive _).mp D.peak.root).1)
      (F.T.tangent_weight_zero D.h_mem),map_zero]

def LineData.Q (g : G.Point K) := D.L g (up d (D.U g))

theorem LineData.Q_one : D.Q 1 = 0 := by
  rw [LineData.Q,LineData.U,localAd_one,up_pos D.peak.root D.e_weight,
    LineData.L,LinearMap.comp_apply,inv_one,localAd_one,D.φ_e]

theorem LineData.Q_torus (g : G.Point K) (t : TorusPoints K F.rank) :
    D.Q (F.T.τ t*g) = D.Q g := by
  simp only [LineData.Q,LineData.L,LineData.U,LinearMap.comp_apply,mul_inv_rev,
    localAd_mul,up_torus]
  rw [← localAd_mul (F.T.τ t)⁻¹,inv_mul_cancel,localAd_one]

end
end PhaseTwo.Span
