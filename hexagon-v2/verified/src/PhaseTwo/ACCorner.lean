import PhaseTwo.ACOuter

/-! # Commutativity at the square in the eight-weight diagram -/

namespace CharTwo.PhaseTwo.AC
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


theorem commutes_signed (red : G.Reductive) (r : d.Root a) (p : F.Parameter b)
    (hb : b ∈ d.signedRoots) (he : Lattice.pair b (d.coroot a) = 0) (t : K) :
    Commute r.n (p.u t) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hne : b ≠ 0 := by
    rcases (d.mem_signedRoots _).mp hb with h|h
    · exact ((d.positive _).mp h).1
    exact neg_ne_zero.mp ((d.positive _).mp h).1
  have href : d.rootReflection a b = b := by rw [reflection_apply,he,zero_smul,sub_zero]
  have hw := r.implements.adjoint p.vector_weight
  rw [href] at hw
  have hv : localAd r.n p.vector = p.vector := by
    by_cases hz : p.vector = 0
    · rw [hz,map_zero]
    obtain ⟨c,hc⟩ := rank.spans hne p.vector_weight hz hw
    have hn : r.n*r.n = 1 := by nth_rw 1 [← r.inv]; exact inv_mul_cancel _
    have hh := localAd_mul r.n r.n p.vector
    rw [hn,localAd_one,hc,map_smul,hc,smul_smul] at hh
    have h1 := smul_left_injective K hz (hh.symm.trans (one_smul K p.vector).symm)
    have heq : c = 1 := by simpa only [mul_self_eq_one_iff,CharTwo.neg_eq,or_self] using h1
    rw [hc,heq,one_smul]
  have hs := p.moved_scaled _ r.implements
  rw [href] at hs
  have hpath : p.moved r.n = p.path := by
    apply hs.unique p.scaled rank.support hd hb
    intro x
    have h := congrArg (fun v : G.lie => v.val.lin x) hv
    change (localAd r.n p.vector).val.lin x = p.vector.val.lin x at h
    rwa [Parameter.moved,Hom.point_eval,← p.vector_apply,← p.vector_apply]
  have hm := p.moved_at r.n t
  rw [hpath,p.path_at] at hm
  exact mul_inv_eq_iff_eq_mul.mp hm.symm

theorem commute_at (red : G.Reductive) (r : d.Root a) (q : d.Root b)
    (hb : b ∈ d.roots) (he : Lattice.pair b (d.coroot a) = 0) : Commute r.n q.n := by
  have hp := commutes_signed red r q.plus ((d.mem_signedRoots _).mpr (Or.inl hb)) he 1
  have hm := commutes_signed red r q.minus
    ((d.mem_signedRoots _).mpr (Or.inr (by rwa [neg_neg]))) (by rw [neg_pair,he,neg_zero]) 1
  rw [q.representative]
  exact (hp.mul_right hm).mul_right hp

theorem corner (red : G.Reductive) (r : d.Root a) (q : d.Root b)
    (hb : b ∈ d.roots) (he : Lattice.pair b (d.coroot a) = 0) (f : A) :
    G.regularL r.n (G.regularL q.n f) = G.regularL q.n (G.regularL r.n f) := by
  rw [← mul_apply_eq_comp,← map_mul,(commute_at red r q hb he).eq,map_mul,mul_apply_eq_comp]

end
end CharTwo.PhaseTwo.AC
