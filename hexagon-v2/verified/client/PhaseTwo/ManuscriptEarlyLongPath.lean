import PhaseTwo.ManuscriptEarlyLongActions
import PhaseTwo.RepRootPath
import PhaseTwo.RepRootCompare

/-! # The degree two adjoint path for a cascade root -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

open CharTwo.Lattice
variable {a : r.F.P} {i : r.I} {x : G.lie}

abbrev Frame.shiftUp (i : r.I) := secondRoot (r.root i)

theorem Frame.path_weight (i : r.I) (hw : r.F.T.Weight a x)
    (hb : -2 ≤ pair a (r.d.coroot i.val)) (z : K) :
    localAd ((r.root i).plus.u z) x =
      x + z • G.model.ad (r.high i) x + z^2 • r.shiftUp i x ∧
      r.shiftUp i x = (r.root i).plus.term x 2 := by
  let t := r.root i
  have hf (z : K) : localAd (t.plus.u z) x =
      x + z • G.model.ad t.plus.vector x + z^2 • t.plus.term x 2 := by
    obtain ⟨N,hN,he⟩ := t.plus.expansion_large x 3
    rw [he,← Finset.sum_subset (Finset.range_mono hN) (fun j _ hj => ?_)]
    · simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_smul,
        t.plus.term_zero,pow_one,t.plus.term_one,G.model.ad_symm x]
    have h₀ : t.plus.term x j = 0 := by
      by_contra hn
      have hj' := Nat.le_of_not_lt (mt Finset.mem_range.mpr hj)
      have h := r.bound (t.plus.term_weight hw j) hn i
      rw [add_pair,smul_pair,r.two] at h
      omega
    rw [h₀,smul_zero]
  have h₂ : r.shiftUp i x = t.plus.term x 2 := by
    change localAd (t.plus.u 1) x - (x + G.model.ad t.plus.vector x) = _
    rw [hf,one_pow,one_smul,one_smul,add_sub_cancel_left]
  exact ⟨by rw [h₂];exact hf z,h₂⟩

theorem Frame.path (hx : x ∈ r.layer i (-2)) (z : K) :
    localAd ((r.root i).plus.u z) x =
      x + z • G.model.ad (r.high i) x + z^2 • r.shiftUp i x := by
  let f := localAd ((r.root i).plus.u z)
  let g := (LinearMap.id : G.lie →ₗ[K] G.lie) + z • G.model.ad (r.high i) + z^2 • r.shiftUp i
  change f x = g x
  rw [← sub_eq_zero,← LinearMap.sub_apply,← LinearMap.mem_ker]
  refine r.test (fun a ha v hv _ => ?_) hx
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  exact (r.path_weight i hv ha.1.ge z).1

theorem Frame.up_layer (hx : x ∈ r.layer i (-2)) :
    r.shiftUp i x ∈ r.layer i 2 := by
  change x ∈ (r.layer i 2).comap (r.shiftUp i)
  refine r.test (fun a ha v hv _ => ?_) hx
  rw [Submodule.mem_comap,(r.path_weight i hv ha.1.ge 1).2]
  apply r.in_band _ ((r.root i).plus.term_weight hv 2)
  constructor
  · rw [add_pair,smul_pair,r.two,ha.1]
    decide
  · intro j hj
    rw [add_pair,smul_pair,r.orth hj,ha.2 j hj,mul_zero,zero_add]

theorem Frame.up_fixed (hx : x ∈ r.V) (i : r.I) [Algebra.FiniteType K B] :
    r.shiftUp i x = 0 := by
  change x ∈ (r.shiftUp i).ker
  refine r.V_test (fun a ha v _ hv _ => ?_) hx
  rw [LinearMap.mem_ker,(r.path_weight i hv (by rw [r.fixed_pair ha];decide) 1).2]
  by_contra hn
  have h := r.bound ((r.root i).plus.term_weight hv 2) hn i
  rw [add_pair,smul_pair,r.two,r.fixed_pair ha] at h
  omega

end
end PhaseTwo.Manuscript.Long
