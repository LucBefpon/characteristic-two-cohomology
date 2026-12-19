import CharTwo.LocalSimpleCoroot

/-!
# The toral kernel for a highest root

The kernel of the differential of the highest root on the torus is
the sum of the perpendicular simple torus and the coroot line.
If the differential vanishes, this sum is direct. The highest coroot
is nonzero in the Lie algebra, by testing against a simple root or
a dual basis character.
-/

namespace CharTwo.AffineGroup.Flag.Data.CorootBasis
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P} {I : Type}
    [Fintype I] (B : d.CorootBasis I) (p : d.RootGroups) (r : d.Root a)

def generators (i : I) : G.lie := (p.root _ (B.mem i)).corootTangent

omit [Fintype I] in
theorem frame : F.T.ToralFrame B.basis (B.generators p) :=
  ⟨fun _ => Root.coroot_mem _,fun i b => by rw [B.basis_eq];exact Root.coroot_pair _ b⟩

theorem expansion : ∑ i, (B.coeff a i : K) • B.generators p i = r.corootTangent :=
  (B.frame p).integral_sum r.coroot_mem r.coroot_pair

def PerpTorus (a : F.P) : Submodule K G.lie :=
  Submodule.span K {v | ∃ i, B.mult a i = 0 ∧ v = B.generators p i}

def Even (a : F.P) : Prop := ∀ i, (B.mult a i : K) = 0

omit [Fintype I] in
theorem char_simple (a : F.P) (i : I) : F.T.dChar a (B.generators p i) = (B.mult a i : K) :=
  (B.frame p).pairing i a

omit [Fintype I] in
theorem perpTorus_le (a : F.P) :
    B.PerpTorus p a ≤ subgroupLie F.T.τ.range ⊓ LinearMap.ker (F.T.dChar a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨(B.frame p).toral i,LinearMap.mem_ker.mpr (by rw [B.char_simple,hi,Int.cast_zero])⟩

include p in
theorem vanishes (he : B.Even a) {x : G.lie} (hx : x ∈ subgroupLie F.T.τ.range) :
    F.T.dChar a x = 0 := by
  rw [← (B.frame p).sum hx,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,B.char_simple,he,smul_zero]

omit [Fintype I] in
include p in
theorem detects (he : ¬B.Even a) :
    ∃ x ∈ subgroupLie F.T.τ.range, F.T.dChar a x ≠ 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp he
  exact ⟨_,(B.frame p).toral i,by rw [B.char_simple];exact hi⟩

theorem kernel_of_total (ha : a ∈ d.roots) (ht : PairTotal (B.coeff a) (B.mult a)) :
    subgroupLie F.T.τ.range ⊓ LinearMap.ker (F.T.dChar a) =
      B.PerpTorus p a ⊔ K ∙ r.corootTangent := by
  apply le_antisymm
  · rintro x ⟨hx,hk⟩
    let v := fun i => F.T.dChar (dualChar B.basis i) x
    have hv : ∑ i, v i • B.generators p i = x := (B.frame p).sum hx
    have hl := LinearMap.mem_ker.mp hk
    rw [← hv,map_sum] at hl
    simp only [map_smul,B.char_simple,smul_eq_mul] at hl
    obtain ⟨t,ht⟩ := ht.parallel v hl
    apply Submodule.mem_sup.mpr
    refine ⟨x - t • r.corootTangent,?_,t • r.corootTangent,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),sub_add_cancel _ _⟩
    rw [← hv,← B.expansion p r,Finset.smul_sum,← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    rw [smul_smul,← sub_smul]
    by_cases hi : B.mult a i = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    rw [ht i hi,sub_self,zero_smul]
    exact Submodule.zero_mem _
  · apply sup_le (B.perpTorus_le p a)
    rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨r.coroot_mem,LinearMap.mem_ker.mpr ?_⟩
    rw [r.coroot_pair,(d.reflection _ ha).1,Int.cast_ofNat,CharTwo.two_eq_zero]

theorem kernel (s : d.Signed) (ha : Highest d.roots a) :
    subgroupLie F.T.τ.range ⊓ LinearMap.ker (F.T.dChar a) =
      B.PerpTorus p a ⊔ K ∙ r.corootTangent :=
  B.kernel_of_total p r ha.1 (B.total s ha)

theorem outside (s : d.Signed) (ha : Highest d.roots a) (he : B.Even a) :
    r.corootTangent ∉ B.PerpTorus p a := by
  classical
  obtain ⟨i,hm,hc,_⟩ := (B.total s ha).zero_pairings he
  have h₀ : B.PerpTorus p a ≤ LinearMap.ker (F.T.dChar (dualChar B.basis i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have hn : j ≠ i := fun h => by rw [h,hm] at hj;contradiction
    apply LinearMap.mem_ker.mpr
    rw [(B.frame p).dual j i,ite_eq_right hn]
  intro hx
  have h := LinearMap.mem_ker.mp (h₀ hx)
  rw [r.coroot_pair,dualChar_pair,show B.basis.repr (d.coroot a) i = 1 from hc,Int.cast_one] at h
  exact one_ne_zero h

include B in
theorem coroot_nonzero (s : d.RootSupport) (ha : Highest d.roots a) :
    r.corootTangent ≠ 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((B.total s.signed ha).total.trans_ne (by decide))
  have hm := ((B.total s.signed ha).zero_iff i).not.mp hi
  unfold mult at hm
  rw [B.basis_eq] at hm
  by_cases he : B.simple i = a
  · apply r.coroot_ne (b := dualChar B.basis i)
    rw [← he,← B.basis_eq,dualChar_self,Int.cast_one]
    exact one_ne_zero
  have g : d.Grade d.roots a := ⟨s.subsystem,ha⟩
  have hl := g.one (B.mem i) he
  have hp := g.nonneg (B.mem i)
  have hn := (d.pair_zero_iff (B.mem i) ha.1).not.mpr hm
  apply r.coroot_ne (b := B.simple i)
  rw [show Lattice.pair (B.simple i) (d.coroot a) = 1 by omega,Int.cast_one]
  exact one_ne_zero

end
end CharTwo.AffineGroup.Flag.Data.CorootBasis
