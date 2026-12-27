import PhaseTwo.ManuscriptEarlyLongStructure

/-! # The residual negative and positive coefficients -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

def Frame.negative : (r.L ⧸ r.Cmap.range) →ₗ[K] r.L :=
  (r.Cmap.range.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr r.Cmap.range.mkQ_surjective)).choose

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Frame.negative_spec (x : r.L ⧸ r.Cmap.range) :
    r.Cmap.range.mkQ (r.negative x) = x :=
  LinearMap.congr_fun (r.Cmap.range.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr r.Cmap.range.mkQ_surjective)).choose_spec x

def Frame.ends : r.W →ₗ[K] r.Ends :=
  r.endEquiv.symm.toLinearMap.comp (LinearMap.snd K r.Z r.E)

def Frame.a : r.W →ₗ[K] r.L :=
  r.negative.comp ((LinearMap.fst K (r.L ⧸ r.Cmap.range) r.H.ker).comp r.ends)

def Frame.b : r.W →ₗ[K] r.L :=
  r.H.ker.subtype.comp ((LinearMap.snd K (r.L ⧸ r.Cmap.range) r.H.ker).comp r.ends)

theorem Frame.b_ker (w : r.W) : r.H (r.b w) = 0 := (r.ends w).2.property

theorem Frame.ends_sq (w : r.W) : r.ends (r.product.rsq w) = 0 :=
  map_zero r.endEquiv.symm

theorem Frame.a_sq (w : r.W) : r.a (r.product.rsq w) = 0 := by
  change r.negative (r.ends (r.product.rsq w)).1 = _
  rw [r.ends_sq]
  exact map_zero _

theorem Frame.b_sq (w : r.W) : r.b (r.product.rsq w) = 0 := by
  change (r.ends (r.product.rsq w)).2.val = _
  rw [r.ends_sq]
  rfl

theorem Frame.ends_zero (w : r.W) (ha : r.a w ∈ r.Cmap.range) (hb : r.b w = 0) : w.2 = 0 := by
  apply r.endEquiv.symm.injective
  rw [map_zero]
  change r.ends w = 0
  refine Prod.ext ?_ (Subtype.ext hb)
  change (r.ends w).1 = 0
  rw [← r.negative_spec (r.ends w).1]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ha

end
end PhaseTwo.Manuscript.Long
