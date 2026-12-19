import CharTwo.LocalHighestAd

/-!
# The perpendicular Levi subspace

The smaller Lie space is the span of the perpendicular root spaces
and the perpendicular simple coroots. It lies in the centralizer,
commutes with the highest coroot tangent and meets its line precisely
as dictated by the toral calculation.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {I : Type}
    {p : d.RootGroups} {a b : F.P} {x : G.lie}

def perpSpace (d : F.Data) (a : F.P) : Submodule K G.lie :=
  Submodule.span K {v | ∃ b ∈ d.perp d.roots a, F.T.Weight b v ∨ F.T.Weight (-b) v}

theorem perpSpace_proj_zero (d : F.Data) (a : F.P) :
    d.perpSpace a ≤ LinearMap.ker (d.weightProj 0) := by
  apply Submodule.span_le.mpr
  rintro v ⟨b,hb,hv⟩
  have hn := ((d.positive _).mp (Finset.mem_filter.mp hb).1).1
  apply LinearMap.mem_ker.mpr
  exact hv.elim (d.weightProj_other (Ne.symm hn)) (d.weightProj_other (Ne.symm (neg_ne_zero.mpr hn)))

theorem perpSpace_middle (d : F.Data) (a : F.P) : d.perpSpace a ≤ d.middle a := by
  apply Submodule.span_le.mpr
  rintro v ⟨b,hb,hv⟩
  have hp := (Finset.mem_filter.mp hb).2
  exact hv.elim (fun hw => d.grade_mem hw hp) (fun hw => d.grade_mem hw (by rw [neg_pair,hp,neg_zero]))

theorem Grade.perpSpace_kernel (g : d.Grade d.roots a) (h : p.RootSpaces) :
    d.perpSpace a ≤ LinearMap.ker (G.model.ad (p.vectors a)) := by
  apply Submodule.span_le.mpr
  rintro v ⟨b,hb,hv⟩
  apply LinearMap.mem_ker.mpr
  exact hv.elim (g.perp_zero p hb)
    (p.commute_negative h.support g.high (Finset.mem_filter.mp hb).1)

namespace CorootBasis
variable (B : d.CorootBasis I)

def levi (p : d.RootGroups) (a : F.P) := B.PerpTorus p a ⊔ d.perpSpace a

theorem toral_middle (d : F.Data) (a : F.P) : subgroupLie F.T.τ.range ≤ d.middle a :=
  fun _ hx => d.grade_mem (F.T.tangent_weight_zero hx) (zero_pair _)

theorem levi_middle (p : d.RootGroups) (a : F.P) : B.levi p a ≤ d.middle a :=
  sup_le ((B.perpTorus_le p a).trans (inf_le_left.trans (toral_middle d a))) (d.perpSpace_middle a)

theorem proj_levi (hx : x ∈ B.levi p a) : d.weightProj 0 x ∈ B.PerpTorus p a := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,d.weightProj_same (F.T.tangent_weight_zero (B.perpTorus_le p a hy).1),
    LinearMap.mem_ker.mp (d.perpSpace_proj_zero a hz),add_zero]
  exact hy

theorem levi_kernel (g : d.Grade d.roots a) (h : p.RootSpaces) :
    B.levi p a ≤ LinearMap.ker (G.model.ad (p.vectors a)) := by
  apply sup_le _ (g.perpSpace_kernel h)
  intro x hx
  obtain ⟨ht,hv⟩ := B.perpTorus_le p a hx
  rw [LinearMap.mem_ker,G.model.ad_symm,F.T.tangent_ad ht (p.vectors_weight g.root),
    F.T.dChar_neg ht,LinearMap.mem_ker.mp hv,neg_zero,zero_smul]

theorem coroot_kernel (p : d.RootGroups) (r : d.Root a) :
    B.levi p a ≤ LinearMap.ker (G.model.ad r.corootTangent) := by
  apply sup_le
  · intro x hx
    exact LinearMap.mem_ker.mpr (r.coroot_orthogonal (zero_pair _) (F.T.tangent_weight_zero
      (B.perpTorus_le p a hx).1))
  apply Submodule.span_le.mpr
  rintro v ⟨b,hb,hv⟩
  have hp := (Finset.mem_filter.mp hb).2
  apply LinearMap.mem_ker.mpr
  exact hv.elim (r.coroot_orthogonal hp) (r.coroot_orthogonal (by rw [neg_pair,hp,neg_zero]))

variable [Fintype I]

theorem coroot_outside (g : d.Grade d.roots a) (r : d.Root a) (h : p.RootSpaces)
    (he : B.Even a) : r.corootTangent ∉ B.levi p a := by
  intro hh
  have hv := B.proj_levi hh
  rw [d.weightProj_same (F.T.tangent_weight_zero r.coroot_mem)] at hv
  exact B.outside p r h.support.signed g.high he hv

end CorootBasis
end
end CharTwo.AffineGroup.Flag.Data
