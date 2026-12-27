import PhaseTwo.ManuscriptOrbitToral
import PhaseTwo.RepStationaryRoots
import PhaseTwo.RepCentralizer
import PhaseTwo.RepFixedSum

/-!
# Rank-one curves in the kernel of a character

A character on the centralizer trivial on its fixed torus kills
every additive curve q. Its tangent therefore annihilates each
negated root pair modulo a toral direction.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration CharTwo.AstraSprint.Orbit
open _root_.PhaseTwo.Rep
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} {a : A} {i : F.P} {v : G.lie}

namespace Character

abbrev H (n : G.Point K) := Subgroup.centralizer ({n} : Set (G.Point K))

structure Test (F : G.Flag) (n : G.Point K) (a : A) : Prop where
  mul : ∀ g ∈ H n, ∀ h ∈ H n, (g*h).eval a = g.eval a * h.eval a
  torus : ∀ t ∈ fixed_torus F n, t.eval a = 1

namespace Test

variable (h : Test F n a)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
include h in
theorem one : (1 : G.Point K).eval a = 1 := h.torus _ (Subgroup.one_mem _)

def kernel : Subgroup (G.Point K) where
  carrier := {g | g ∈ H n ∧ g.eval a = 1}
  one_mem' := ⟨(H n).one_mem,h.one⟩
  mul_mem' := by
    rintro g u ⟨hg,he⟩ ⟨hu,hf⟩
    exact ⟨(H n).mul_mem hg hu,by rw [h.mul g hg u hu,he,hf,one_mul]⟩
  inv_mem' := by
    rintro g ⟨hg,he⟩
    refine ⟨(H n).inv_mem hg,?_⟩
    have hi := h.mul g hg g⁻¹ ((H n).inv_mem hg)
    rwa [mul_inv_cancel,h.one,he,one_mul,eq_comm] at hi

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem le : neutral h.kernel ≤ H n := (neutral_le h.kernel).trans (fun _ hx => hx.1)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem on_kernel {g : G.Point K} (hg : g ∈ neutral h.kernel) :
    g.eval a = 1 := (neutral_le h.kernel hg).2

omit [Algebra.FiniteType K A] in
theorem q_mem (hi : n * n = 1) (hi' : i ∈ d.roots) (q : d.Root i)
    (hq : Root.NCompatible n q) (t : K) :
    Root.q q t ∈ neutral h.kernel := by
  have hc : G.Connected (Set.range (Root.q q)) := by
    have he : Set.range (Root.q q) = (conjugate (q.plus.u 1)).point '' Set.range q.minus.u := by
      ext g
      simp only [Set.mem_range,Set.mem_image,exists_exists_eq_and,conjugate_at,
        q.plus.involution,Root.q]
    rw [he]
    exact q.minus.connected_line.image _
  refine subset_neutral (S := Set.range (Root.q q)) ?_ hc ⟨0,Root.q_zero q⟩ ⟨t,rfl⟩
  rintro _ ⟨s,rfl⟩
  have hu : Root.q q s ∈ H n := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have he := hq.q_comm hi hi' s
    rw [← inv_eq_of_mul_eq_one_right hi,mul_inv_eq_iff_eq_mul,inv_eq_of_mul_eq_one_right hi] at he
    exact he.symm
  refine ⟨hu,?_⟩
  apply frobenius_inj K 2
  change (Root.q q s).eval a ^ 2 = (1:K)^2
  rw [one_pow,sq,← h.mul _ hu _ hu,← Root.q_add,CharTwo.add_self_eq_zero,Root.q_zero,h.one]

theorem positive [IsDomain A] (r : d.RootRank) (hd : d.NoDouble) (hn : F.Implements n w.toLinearMap)
    (hi : n * n = 1) (hi' : i ∈ d.roots) (hw : w i = -i) (hv : F.T.Weight i v) :
    diffOp n v ∈ subgroupLie (neutral h.kernel) ⊔ subgroupLie F.T.τ.range := by
  obtain ⟨q,hq⟩ := compatible_negated r hd hn hi hi' hw ((r.rootGroups hd).root i hi')
  obtain ⟨c,rfl⟩ := r.spans ((d.positive _).mp hi').1 q.plus.vector_weight
    (q.plus_vector r.support hd hi') hv
  rw [map_smul]
  apply Submodule.smul_mem
  have hm : diffOp n q.plus.vector + q.corootTangent ∈ subgroupLie (neutral h.kernel) := by
    intro z hz
    have ho := hz 1 (neutral h.kernel).one_mem
    rw [Point.one_eval,Algebra.algebraMap_self_apply] at ho
    have hh := DefectGood.q_velocity hi hi' q hq z
    unfold Symbol.RationalPath.First at hh
    exact hh.vanish (fun t => sub_eq_zero.mpr ((hz _ (h.q_mem hi hi' q hq t)).trans ho.symm))
  exact Submodule.mem_sup.mpr ⟨_,hm,_,Submodule.neg_mem _ q.coroot_mem,add_neg_cancel_right _ _⟩

theorem paired [IsDomain A] (r : d.RootRank) (hd : d.NoDouble) (hn : F.Implements n w.toLinearMap)
    (hi : n * n = 1) (hi' : i ∈ d.signedRoots) (hw : w i = -i) (hv : F.T.Weight i v) :
    diffOp n v ∈ subgroupLie (neutral h.kernel) ⊔ subgroupLie F.T.τ.range := by
  rcases (d.mem_signedRoots _).mp hi' with hp | hm
  · exact h.positive r hd hn hi hp hw hv
  have hwt : F.T.Weight (-i) (localAd n v) := by
    have he : F.T.Weight (w i) (localAd n v) := hn.adjoint hv
    rwa [hw] at he
  have he : diffOp n v = diffOp n (localAd n v) := by
    rw [diffOp_apply,diffOp_apply,← localAd_mul,hi,localAd_one,add_comm]
  rw [he]
  exact h.positive r hd hn hi hm (by rw [map_neg,hw]) hwt

end Test
end Character

end PhaseTwo.ManuscriptOrbit
