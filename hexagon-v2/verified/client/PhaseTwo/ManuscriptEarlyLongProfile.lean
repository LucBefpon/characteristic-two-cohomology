import PhaseTwo.ManuscriptEarlyLongArrows
import PhaseTwo.ManuscriptEarlyLongIntersection

/-! # Root support for the end directions and the shifted lines -/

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

/-- The integral pairings with the cascade, before reduction to K. -/
def Frame.profile (i : r.I) (k : ℤ) (a : r.F.P) : Prop :=
  pair a (r.d.coroot i.val) = k ∧ ∀ j : r.I, i ≠ j → pair a (r.d.coroot j.val) = 0

abbrev Frame.layer [Algebra.FiniteType K A] (i : r.I) (k : ℤ) := r.band (r.profile i k)

variable {a b : r.F.P} {i j : r.I} {x y : G.lie} {k l : ℤ}

theorem Frame.high_profile (i : r.I) : r.profile i 2 i.val :=
  ⟨r.two i,fun _ h => r.orth h⟩

theorem Frame.low_profile (i : r.I) : r.profile i (-2) (-i.val) := by
  constructor
  · rw [neg_pair,r.two]
  intro j h
  rw [neg_pair,r.orth h,neg_zero]

theorem Frame.high_signed (i : r.I) : i.val ∈ r.d.signedRoots :=
  (r.d.mem_signedRoots _).mpr (.inl (r.hc.sub i.property))

theorem Frame.low_signed (i : r.I) : -i.val ∈ r.d.signedRoots := signed_neg (r.high_signed i)

theorem Frame.low_weight (i : r.I) : r.F.T.Weight (-i.val) (r.low i) :=
  r.p.vectors_weight (r.hc.sub i.property)

theorem Frame.high_weight (i : r.I) : r.F.T.Weight i.val (r.high i) :=
  (r.root i).plus.vector_weight

theorem Frame.low_ne (i : r.I) : r.low i ≠ 0 := by
  rw [r.low_eq]
  exact r.spaces.minus_nonzero (r.hc.sub i.property)

theorem Frame.high_ne (i : r.I) : r.high i ≠ 0 := r.spaces.plus_nonzero (r.hc.sub i.property)

variable [Algebra.FiniteType K A]

theorem Frame.low_layer (i : r.I) : r.low i ∈ r.layer i (-2) :=
  r.in_band (r.low_profile i) (r.low_weight i)

theorem Frame.high_layer (i : r.I) : r.high i ∈ r.layer i 2 :=
  r.in_band (r.high_profile i) (r.high_weight i)

theorem Frame.bound (hw : r.F.T.Weight a x) (hn : x ≠ 0) (i : r.I) :
    -3 ≤ pair a (r.d.coroot i.val) ∧ pair a (r.d.coroot i.val) ≤ 3 := by
  by_cases ha : a = 0
  · rw [ha,zero_pair]
    omega
  have h := abs_pair_le_three r.signed r.nd (r.signed_of ha hw hn) (r.high_signed i)
  rwa [signedCoroot_of_mem_roots r.d (r.hc.sub i.property)] at h

theorem Frame.exclusive (hw : r.F.T.Weight a x) (hn : x ≠ 0) (hij : i ≠ j)
    (hi : pair a (r.d.coroot i.val) = 2 ∨ pair a (r.d.coroot i.val) = -2)
    (hj : pair a (r.d.coroot j.val) = 2 ∨ pair a (r.d.coroot j.val) = -2) : False := by
  have hz : a ≠ 0 := by intro h; rw [h,zero_pair] at hi; omega
  refine cascade_at_most_one_two r.signed r.nd r.hc (r.signed_of hz hw hn) i.property j.property
    (fun h => hij (Subtype.ext h)) ?_ ?_ ?_ ?_ hi hj
  · intro h; rw [h,r.orth hij] at hj; omega
  · intro h; rw [h,neg_pair,r.orth hij] at hj; omega
  · intro h; rw [h,r.orth (Ne.symm hij)] at hi; omega
  · intro h; rw [h,neg_pair,r.orth (Ne.symm hij)] at hi; omega

theorem Frame.mutual (hx : x ∈ r.layer i k) (hy : y ∈ r.layer j l) (hij : i ≠ j)
    (hk : k = 2 ∨ k = -2) (hl : l = 2 ∨ l = -2) : G.model.ad x y = 0 := by
  change G.model.ad x y ∈ (⊥ : Submodule K G.lie)
  refine r.band_ad hx hy fun a ha b hb u v hu hv _ _ => ?_
  by_contra hn
  refine r.exclusive (hu.ad hv) hn hij ?_ ?_
  · rw [add_pair,ha.1,hb.2 _ (Ne.symm hij),add_zero]
    exact hk
  · rw [add_pair,hb.1,ha.2 _ hij,zero_add]
    exact hl

theorem Frame.layer_comm (hx : x ∈ r.layer i k) (hy : y ∈ r.layer i k)
    (hk : k = 2 ∨ k = -2) : G.model.ad x y = 0 := by
  change G.model.ad x y ∈ (⊥ : Submodule K G.lie)
  refine r.band_ad hx hy fun a ha b hb u v hu hv _ _ => ?_
  by_contra hn
  have h := r.bound (hu.ad hv) hn i
  rw [add_pair,ha.1,hb.1] at h
  omega

theorem Frame.layer_square (hx : x ∈ r.layer i k)
    (hk : k = 2 ∨ k = -2) : G.rsq x = 0 := by
  change G.rsq x ∈ (⊥ : Submodule K G.lie)
  refine r.band_square hx (fun _ hu _ hv => r.layer_comm hu hv hk)
    (fun a ha v hv _ => r.root_square ?_ hv)
  intro h
  have hh := ha.1
  rw [h,zero_pair] at hh
  omega

end
end PhaseTwo.Manuscript.Long
