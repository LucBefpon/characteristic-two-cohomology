import PhaseTwo.ManuscriptEarlyLongQuotient
import PhaseTwo.ManuscriptEarlyLongComponents

/-! # The actual restricted algebra of Lemma 5.2 -/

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

open CharTwo.G2SL4

abbrev Frame.Z := M.lie ⧸ r.D₀
abbrev Frame.E := Fin (r_w r.w - a_w r.w) → K
abbrev Frame.W := r.Z × r.E

theorem Frame.D₀_central (v : M.lie) (hv : v ∈ r.D₀) (y : M.lie) :
    (restrictedLieOfGroup M).bracket v y = 0 := by
  apply r.ι.inj_tangent r.embed.closed
  rw [map_zero]
  have h : G.model.ad (r.ι.tangent v) (r.ι.tangent y) = 0 :=
    r.D_central hv ⟨_,rfl⟩
  apply Subtype.ext
  change r.ι.dual (v.val * y.val + y.val * v.val) = _
  rw [map_add,map_mul,map_mul]
  exact (G.model_ad (r.ι.tangent v) (r.ι.tangent y)).symm.trans (congrArg Subtype.val h)

theorem Frame.D₀_square (v : M.lie) (hv : v ∈ r.D₀) :
    (restrictedLieOfGroup M).rsq v ∈ r.D₀ := by
  change r.ι.tangent (M.rsq v) ∈ r.D
  exact (show r.ι.tangent (M.rsq v) = G.rsq (r.ι.tangent v) from
    r.ι.tangent_sq v).symm ▸ r.D_square hv

def Frame.quotient : RestrictedLie K r.Z :=
  centralQuotient (restrictedLieOfGroup M) r.D₀ r.D₀_central r.D₀_square

def Frame.product : RestrictedLie K r.W := extraLines r.quotient

theorem Frame.product_sq (v : M.lie) (e : r.E) :
    r.product.rsq (r.D₀.mkQ v,e) = (r.D₀.mkQ (M.rsq v),0) := rfl

theorem Frame.product_bracket (v v' : M.lie) (e e' : r.E) :
    r.product.bracket (r.D₀.mkQ v,e) (r.D₀.mkQ v',e') =
      (r.D₀.mkQ ((restrictedLieOfGroup M).bracket v v'),0) := rfl

/-- A section of the quotient, before adjusting the defect coordinates. -/
def Frame.sectionMap : r.Z →ₗ[K] M.lie :=
  (r.D₀.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr r.D₀.mkQ_surjective)).choose

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Frame.quot_section (x : r.Z) : r.D₀.mkQ (r.sectionMap x) = x :=
  LinearMap.congr_fun (r.D₀.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr r.D₀.mkQ_surjective)).choose_spec x

def Frame.raw : r.W →ₗ[K] G.lie :=
  r.ι.tangent.comp (r.sectionMap.comp (LinearMap.fst K r.Z r.E))

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Frame.raw_mem (w : r.W) : r.raw w ∈ r.V := ⟨r.sectionMap w.1,rfl⟩

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Frame.raw_zero (w : r.W) (h : r.raw w ∈ r.D) : w.1 = 0 := by
  rw [← r.quot_section w.1]
  exact (Submodule.Quotient.mk_eq_zero r.D₀).mpr h

theorem Frame.raw_error (w : r.W) : G.rsq (r.raw w) - r.raw (r.product.rsq w) ∈ r.D := by
  let v := r.sectionMap w.1
  have he : r.product.rsq w = (r.D₀.mkQ (M.rsq v),0) := by
    rw [← r.product_sq v w.2]
    change _ = r.product.rsq (r.D₀.mkQ (r.sectionMap w.1),_)
    rw [r.quot_section]
  have hh : M.rsq v - r.sectionMap (r.D₀.mkQ (M.rsq v)) ∈ r.D₀ := by
    apply (Submodule.Quotient.mk_eq_zero r.D₀).mp
    rw [← Submodule.mkQ_apply,map_sub,r.quot_section,sub_self]
  change G.rsq (r.ι.tangent v) - r.ι.tangent (r.sectionMap (r.product.rsq w).1) ∈ r.D
  rw [he,← (show r.ι.tangent (M.rsq v) = G.rsq (r.ι.tangent v) from r.ι.tangent_sq v),← map_sub]
  exact hh

end
end PhaseTwo.Manuscript.Long
