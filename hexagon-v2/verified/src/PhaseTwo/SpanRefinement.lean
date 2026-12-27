import PhaseTwo.SpanDenominator

/-! # Reading the quadratic refinement when the short coroot tangent survives -/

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

structure Refines (D : LineData B) (r : G.Point K → K) : Prop where
  base : r 1 = 0
  torus : ∀ t g, r (F.T.τ t * g) = r g
  passive : ∀ ⦃a⦄, SimpleSign d a → a ∈ d.signedRoots → ¬ B.short a →
    ∀ (q : F.Parameter a) t g, r (q.u t * g) = r g
  active : ∀ ⦃a⦄, B.short a → ∀ ⦃i⦄, Axis D a i →
    ∀ t g, r (D.u i t * g) = r g + t * D.L g (D.U i)

theorem Refines.square {r : G.Point K → K} (hr : Refines D r) (h : B.sparse) (g : G.Point K) :
    r g^2 = D.Q g := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  apply by_simple B.red (rank.rootGroups hd) (fun g => r g^2 = D.Q g) _ _ _ g
  · rw [hr.base,D.Q_one,zero_pow (by decide : 2 ≠ 0)]
  · intro t y hy
    rw [hr.torus,D.Q_torus,hy]
  intro i t y hy
  have step {b} (hs : SimpleSign d b) (hb : b ∈ d.signedRoots) (q : F.Parameter b) :
      r (q.u t * y)^2 = D.Q (q.u t * y) := by
    by_cases ha : B.short b
    · obtain ⟨j,hj,c,hc⟩ := D.axis ha q
      rw [hc]
      change r (D.u j (c*t) * y)^2 = D.Q (D.u j (c*t) * y)
      rw [hr.active ha hj,D.Q_short h _ _ _ ha hj,_root_.add_sq,
        show (2 : K) = 0 from by simp,zero_mul,zero_mul,add_zero,hy]
    rw [hr.passive hs hb ha,D.Q_passive hs hb ha,hy]
  have hi := (d.mem_signedRoots _).mpr (.inl (node_root i))
  exact ⟨step (.inl i.property) hi _,step (.inr (by rw [neg_neg]; exact i.property)) (signed_neg hi) _⟩

theorem zero_torus (d : F.Data) (t : TorusPoints K F.rank) (v : G.lie) :
    d.weightProj 0 (localAd (F.T.τ t) v) = d.weightProj 0 v := by
  rw [← d.adSplit.sum_proj v,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let y := d.weightProj b v
  change d.weightProj 0 (localAd (F.T.τ t) y) = d.weightProj 0 y
  have hw : F.T.Weight b y := d.weightProj_weight _ _
  rw [hw t,map_smul]
  by_cases hb : b = 0
  · rw [hb,character_zero,Units.val_one,one_smul]
  rw [d.weightProj_other (Ne.symm hb) hw,smul_zero]

theorem LineData.survives (h : B.sparse) (l : Module.Dual K G.lie) (hl : l D.h = 1) :
    Refines D (fun g => l (d.weightProj 0 (D.U g))) := by
  constructor
  · rw [LineData.U,localAd_one,d.weightProj_other (Ne.symm ((d.positive _).mp D.peak.root).1)
      D.e_weight,map_zero]
  · intro t g
    rw [D.U_mul,zero_torus]
  · intro b hs hb hn q t g
    rw [D.U_mul,(B.passive hs hb hn q t (D.U_mem g)).2]
  intro b hb i hi t g
  have hn := d.signedRoot_ne ⟨b,B.signed hb.1⟩
  rw [D.U_mul,LineData.u,D.pure_shear h]
  simp only [map_add,map_smul,d.weightProj_same (F.T.tangent_weight_zero D.h_mem),
    d.weightProj_other (Ne.symm hn) hi.pos,smul_zero,add_zero,hl,smul_eq_mul,mul_one,
    D.symmetric i g]

theorem Samples.survives (S : Samples D H n) (h : B.sparse) (hn : D.h ≠ 0) : S.vanishes := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hn
  apply S.vanishes_of_reads h ((D.survives h l hl).square h)
  intro i
  refine ⟨matrix (D.U i) (l.comp (d.weightProj 0)),?_⟩
  change ρ n _ = _
  funext y
  rw [ρ_apply,matrix_eval,S.shift h,LinearMap.comp_apply,Samples.X]
  simp only [map_smul,map_add,d.weightProj_same (F.T.tangent_weight_zero D.h_mem),
    hl,smul_eq_mul,mul_comm]

end
end PhaseTwo.Span
