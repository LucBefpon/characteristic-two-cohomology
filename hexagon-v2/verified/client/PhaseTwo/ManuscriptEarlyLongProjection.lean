import PhaseTwo.ManuscriptEarlyLongShift

/-! # Projecting onto the middle lines and shifting down -/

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

open scoped Classical
variable {a : r.F.P} {x : G.lie} {i j : r.I}

def Frame.proj (i : r.I) : G.lie →ₗ[K] G.lie :=
  ∑ a ∈ r.d.signedRoots.filter (r.mid i), r.d.weightProj a

theorem Frame.proj_mem (i : r.I) (x : G.lie) : r.proj i x ∈ r.Middle i := by
  rw [proj,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun a h =>
    r.in_band (Finset.mem_filter.mp h).2 (r.d.weightProj_weight _ _)

theorem Frame.proj_coord (i : r.I) (a : r.F.P) (x : G.lie) :
    r.d.weightProj a (r.proj i x) = if r.mid i a then r.d.weightProj a x else 0 := by
  rw [proj,LinearMap.sum_apply,map_sum]
  split
  · next h =>
    rw [Finset.sum_eq_single a]
    · exact r.d.weightProj_same (r.d.weightProj_weight a x)
    · exact fun b _ hb => r.d.weightProj_other (Ne.symm hb) (r.d.weightProj_weight b x)
    · exact fun hn => (hn (Finset.mem_filter.mpr ⟨r.mid_signed h,h⟩)).elim
  · next h =>
    exact Finset.sum_eq_zero fun b hb =>
      r.d.weightProj_other (fun he => h (he.symm ▸ (Finset.mem_filter.mp hb).2))
        (r.d.weightProj_weight b x)

theorem Frame.proj_same (hx : x ∈ r.Middle i) : r.proj i x = x := by
  apply sub_eq_zero.mp
  apply r.d.weightProj_induction ⊥
  intro a
  rw [map_sub,r.proj_coord,Submodule.mem_bot,sub_eq_zero]
  split
  · rfl
  · next h => exact (hx _ h).symm

theorem Frame.proj_other (hx : x ∈ r.Middle j) (hij : i ≠ j) : r.proj i x = 0 := by
  rw [proj,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun _ ha => hx _ fun h => hij (r.unique (Finset.mem_filter.mp ha).2 h)

theorem Frame.proj_plain (hx : x ∈ r.Plain) (i : r.I) : r.proj i x = 0 := by
  rw [proj,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun _ ha => hx _ fun h => h.2 i (Finset.mem_filter.mp ha).2

def Frame.lowering (i : r.I) : G.lie →ₗ[K] G.lie :=
  let f := r.raiseMap i
  let g := (f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)).choose
  (r.Lower i).subtype.comp (g.comp ((r.proj i).codRestrict f.range
    (fun x => r.raise_surj i (r.proj_mem i x))))

theorem Frame.lowering_mem (i : r.I) (x : G.lie) : r.lowering i x ∈ r.Lower i :=
  Subtype.property _

theorem Frame.lowering_eq (i : r.I) (x : G.lie) :
    G.model.ad (r.high i) (r.lowering i x) = r.proj i x :=
  let f := r.raiseMap i
  congrArg Subtype.val (LinearMap.congr_fun (f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)).choose_spec
    ⟨r.proj i x,r.raise_surj i (r.proj_mem i x)⟩)

end
end PhaseTwo.Manuscript.Long
