import PhaseTwo.RepRank
import PhaseTwo.RepDetected

/-!
# The exchanged-root obstruction vanishes on the open label

A positive obstruction would conjugate the normalizer into a cell
with strictly lower lowest weight. This uses the closed A₂ calculation
for the actual root parameters.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

theorem minimal_omega_empty (red : G.Reductive)
    {x : A} (hx : x ≠ 0) (hh : d.weights.Highest G.regularL d.rootSum x)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : n⁻¹ = n) (hl : MinimalHeight d n w x) : Omega d w = ∅ := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hp : OmegaPos d w = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have he := (mem_OmegaPos.mp ha).2
    have hfix : w a = a :=
      (Finset.mem_filter.mp ((mem_Omega d).mp (mem_OmegaPos.mp ha).1).1).2
    let p := rank.rootGroups hd
    have hs : p.RootSpaces := rank.spaces hd
    have hw := weyl_of_normalizer red d hn hi
    have hn₂ : n ^ 2 = 1 := by rw [sq]; exact inv_eq_iff_mul_eq_one.mp hi
    obtain ⟨b,_,q,t,_,hg,u,v,hu,hv,huv⟩ :=
      conj_by_exchanged_A2_pair hs rank.central hd hw hn hn₂ ha
    let r := p.root a he
    have hc : IsConj n (u * (r.n * n) * v) := by
      refine isConj_iff.mpr ⟨q.u t * (n * q.u t * n),?_⟩
      exact hg.trans huv
    have hm : F.Implements (r.n * n) (w.trans (reflEquiv d a he)).toLinearMap :=
      r.implements.mul hn
    have hle := hl _ hc _ (cell_lowest red hx hh hu.1 hm hv.1)
    change d.height (w d.rootSum) ≤ d.height (reflEquiv d a he (w d.rootSum)) at hle
    rw [refl_apply,fixed_pair hn he hfix,height,height,sub_pair,smul_pair] at hle
    exact (sub_lt_self _ (mul_pos (sum_regular rank.support he)
      (rank.support.positive a he))).not_ge hle
  have hc := two_mul_OmegaPos_card rank.support.signed w
  rw [hp,Finset.card_empty,mul_zero] at hc
  exact Finset.card_eq_zero.mp hc.symm

theorem exists_unobstructed (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ g : G.Point K, OpenAt F (expPoint red (tr x g)).val ∧
      ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements (expPoint red (tr x g)).val w.toLinearMap ∧
      WeylInvolution d w ∧ Omega d w = ∅ ∧
      (∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) := by
  obtain ⟨n,hc,hi,ho,w,hn,_,a,ha,hh,hl⟩ :=
    exists_open_normalizer red d (expPoint red x).val (expPoint red x).property
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  have he : (expPoint red (tr x g)).val = n := (expPoint_equivariant red g x).trans hg
  refine ⟨g,?_⟩
  rw [he]
  exact ⟨ho,w,hn,weyl_of_normalizer red d hn hi,minimal_omega_empty red ha hh hn hi hl,
    minimal_signs red ha hh hn hi hl⟩


end PhaseTwo.Rep
