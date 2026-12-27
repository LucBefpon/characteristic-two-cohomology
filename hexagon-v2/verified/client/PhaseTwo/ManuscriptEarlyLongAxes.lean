import PhaseTwo.ManuscriptEarlyLongFrame

/-! # Evaluating the cascade on torus tangents -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

open CharTwo.Lattice

def Frame.Cmap : (Fin r.F.rank → K) →ₗ[K] r.L :=
  LinearMap.pi fun i => (r.F.T.dChar i.val).comp r.axes

def Frame.H : r.L →ₗ[K] G.lie := Fintype.linearCombination K r.axis

theorem Frame.Cmap_apply (x : Fin r.F.rank → K) (i : r.I) :
    r.Cmap x i = ∑ j, (i.val j : K) * x j := toralAxes_char r.F x i.val

theorem Frame.H_apply (u : r.L) : r.H u = ∑ i, u i • r.axis i :=
  Fintype.linearCombination_apply K r.axis u

theorem Frame.H_toral (u : r.L) : r.H u ∈ r.T := by
  rw [r.H_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (r.root i).coroot_mem

theorem Frame.H_char (u : r.L) (a : r.F.P) :
    r.F.T.dChar a (r.H u) = ∑ i, u i * (pair a (r.d.coroot i.val) : K) := by
  rw [r.H_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,axis,Root.coroot_pair]

variable [Algebra.FiniteType K A]

theorem Frame.diff (x : Fin r.F.rank → K) :
    r.H (r.Cmap x) = (LinearMap.id - localAd r.n : G.lie →ₗ[K] G.lie) (r.axes x) := by
  have ht := toralAxes_mem r.F x
  have ht' := toral_localAd_mem r.rank r.hn ht
  apply sub_eq_zero.mp
  apply r.F.T.dChar_detect (r.T.sub_mem (r.H_toral _) (r.T.sub_mem ht ht'))
  intro a
  rw [map_sub,sub_eq_zero,r.H_char,map_sub,
    toral_localAd_char r.hn r.hi ht]
  let e : r.F.P →+ K :=
    ⟨⟨fun b => r.F.T.dChar b (r.axes x),r.F.T.dChar_zero ht⟩,r.F.T.dChar_add ht⟩
  change _ = e a - e (r.w a)
  rw [← map_sub,r.hc.expand,← Finset.sum_attach r.C,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,zsmul_eq_mul,mul_comm]
  rfl

theorem Frame.D_eq : r.D = (r.H.comp r.Cmap).range := by
  have he : r.H.comp r.Cmap = (LinearMap.id - localAd r.n).comp r.axes :=
    LinearMap.ext r.diff
  rw [he]
  rfl

theorem Frame.D_toral : r.D ≤ r.T := by
  rw [r.D_eq]
  rintro _ ⟨x,rfl⟩
  exact r.H_toral _

end
end PhaseTwo.Manuscript.Long
