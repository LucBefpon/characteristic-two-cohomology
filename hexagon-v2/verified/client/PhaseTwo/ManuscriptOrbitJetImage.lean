import PhaseTwo.ManuscriptOrbitJetKernel
import PhaseTwo.IntervalLift

/-!
# The moving part of the obstruction image

A vector in the moving Levi lifts there. Its obstruction therefore has
a representative in the moving Lie algebra. Projection onto any fixed
root kills that representative and also kills the differential image.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P} {a : F.P} {x : G.lie}

def movingKernel (F : G.Flag) (n : G.Point K) : Submodule K G.lie :=
  subgroupLie (moving_group F n) ⊓ (diffOp n).ker

def movingSum (F : G.Flag) (n : G.Point K) : Submodule K G.lie :=
  subgroupLie (central n) ⊔ movingKernel F n

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem movingSum_le (F : G.Flag) (n : G.Point K) : movingSum F n ≤ (diffOp n).ker := by
  apply sup_le _ inf_le_right
  intro u hu
  exact (mem_diff_kernel n u).mpr (centralizer_ad hu (Set.mem_singleton _))

theorem moving_weight (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (hm : w a = -a) (hx : F.T.Weight a x) :
    x ∈ subgroupLie (moving_group F n) := by
  obtain ⟨s,π,hπ,hker,hτ⟩ := fixed_quotient hn (action_involutive hn ((invol_iff _).mp hi))
  rw [moving_group,← hτ,← Torus.central_top]
  apply Interval.central_of_ad red
  intro t
  rw [subtorus_at,hx,character_pull,(hker a).mpr hm,character_zero,Units.val_one,one_smul]

theorem moving_projection (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ha : a ∈ fixedRoots d w) (hx : x ∈ subgroupLie (moving_group F n)) :
    d.weightProj a x = 0 := by
  obtain ⟨s,π,hπ,hker,hτ⟩ := fixed_quotient hn (action_involutive hn ((invol_iff _).mp hi))
  have ht := (moving_data red d hn ((invol_iff _).mp hi)).2.2.1
  have hp := d.weightProj_subgroup ht hx a
  rw [moving_group,← hτ,← Torus.central_top] at hp
  by_contra hne
  have he := (hker a).mp (subcentral_weight F.T hπ hp (d.weightProj_weight a x) hne)
  obtain ⟨ha,hf⟩ := Finset.mem_filter.mp ha
  have hv : a = -a := hf.symm.trans he
  apply d.signedRoot_ne ⟨a,ha⟩
  funext i
  have h := congrFun hv i
  rw [Pi.neg_apply] at h
  change a i = 0
  omega

theorem moving_obs (red : G.Reductive) (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (v : (diffOp n).ker)
    (hv : v.val ∈ subgroupLie (moving_group F n)) :
    ∃ b ∈ subgroupLie (moving_group F n), obsMap red.smooth hi v = Submodule.Quotient.mk b := by
  let H := moving_group F n
  obtain ⟨u,hu⟩ := (Hull.tangent H).symm.le hv
  obtain ⟨j,hj₀,hj₁⟩ := tangent_jet _ (Hull.smooth H (neutral_connected _)) u
  let g := (Hull.incl H).point j
  have hg₀ : term G 0 g.eval.toLinearMap = 1 := by
    apply Dual.ext
    intro a
    exact congrArg (fun z : (Hull.scheme H).Dual => z.lin (Hull.π H a)) hj₀
  have hg₁ : term G 1 g.eval.toLinearMap = v.val.val := by
    rw [← hu]
    apply Dual.ext
    intro a
    exact congrArg (fun z : (Hull.scheme H).Dual => z.lin (Hull.π H a)) hj₁
  obtain ⟨hm,_⟩ := (moving_data red d hn ((invol_iff _).mp hi)).2.2.2
  let S := (closed H).points (CoeffRing K)
  have hN : base (CoeffRing K) n ∈ S :=
    (closed H).extend (Algebra.ofId K _) n ⟨Hull.member H hm,rfl⟩
  have hg : g ∈ S := ⟨j,rfl⟩
  have he : commJet g n ∈ S :=
    S.mul_mem (S.mul_mem (S.mul_mem hg hN) (S.inv_mem hg)) hN
  refine ⟨obsLift hi hg₀ hg₁ v.property,?_,obsMap_eq_of_lift red.smooth hi hg₀ hg₁⟩
  intro b hb
  change CharTwo.Local.Jet.component 2 ((commJet g n).eval b) = 0
  have hz : (commJet g n).eval b = 0 := ((closed H).test _ _).mp he hb
  rw [hz,map_zero]

theorem sum_obs (red : G.Reductive) (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (v : (diffOp n).ker) (hv : v.val ∈ movingSum F n) :
    ∃ b ∈ subgroupLie (moving_group F n), obsMap red.smooth hi v = Submodule.Quotient.mk b := by
  obtain ⟨u,hu,z,hz,he⟩ := Submodule.mem_sup.mp hv
  have hu' : u ∈ (diffOp n).ker := movingSum_le F n (Submodule.mem_sup_left hu)
  let x : (diffOp n).ker := ⟨u,hu'⟩
  let y : (diffOp n).ker := ⟨z,hz.2⟩
  have hs : v = x + y := Subtype.ext he.symm
  rw [hs,obsMap_add,(obs_zero_iff red hi x).mpr hu,zero_add]
  exact moving_obs red d hn hi y hz.1

end PhaseTwo.ManuscriptOrbit
