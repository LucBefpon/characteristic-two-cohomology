import PhaseTwo.ManuscriptEarlyElevenConjugate

/-! # A choice of rank-one data by positive height descent -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem descends (hs : d.RootSupport) (ha : a ∈ simpleRoots d.roots)
    (hc : c ∈ d.roots) (hx : 0 < pair c (d.coroot a)) :
    (d.height (d.rootReflection a c)).toNat < (d.height c).toNat := by
  have hpos := mul_pos hx (hs.positive a (mem_simpleRoots.mp ha).1)
  have h := hs.positive c hc
  unfold height at *
  rw [reflection_apply,sub_pair,smul_pair]
  omega

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem lower (hs : d.RootSupport) (hc : c ∈ d.roots) :
    ∃ a ∈ simpleRoots d.roots, 0 < pair c (d.coroot a) :=
  OrbitFieldMarkedPair.positive_simple hs.subsystem hs.positive hc

/-- Choose one descent at each positive nonsimple root. -/
def descend (hs : d.RootSupport) (p : d.RootGroups) (c : F.P) : G.lie × G.lie :=
  if hc : c ∈ d.roots then
    if c ∈ simpleRoots d.roots then vectors (p.root c hc)
    else
      let u := lower hs hc
      move (p.root u.choose (mem_simpleRoots.mp u.choose_spec.1).1).n
        (descend hs p (d.rootReflection u.choose c))
  else 0
termination_by (d.height c).toNat
decreasing_by exact descends hs u.choose_spec.1 hc u.choose_spec.2

omit [Algebra.FiniteType K A] in
theorem descend_simple (hs : d.RootSupport) (p : d.RootGroups) (ha : a ∈ simpleRoots d.roots) :
    descend hs p a = vectors (p.root a (mem_simpleRoots.mp ha).1) := by
  rw [descend,dite_eq_left (mem_simpleRoots.mp ha).1,ite_eq_left ha]

omit [Algebra.FiniteType K A] in
theorem descend_some (hs : d.RootSupport) (p : d.RootGroups)
    (hc : c ∈ d.roots) (hn : c ∉ simpleRoots d.roots) :
    ∃ (a : F.P) (ha : a ∈ simpleRoots d.roots), 0 < pair c (d.coroot a) ∧
      descend hs p c = move (p.root a (mem_simpleRoots.mp ha).1).n
        (descend hs p (d.rootReflection a c)) := by
  let u := lower hs hc
  refine ⟨u.choose,u.choose_spec.1,u.choose_spec.2,?_⟩
  rw [descend,dite_eq_left hc,ite_eq_right hn]

theorem descend_root [IsDomain A] (rank : d.RootRank) (hd : d.NoDouble) (p : d.RootGroups)
    (c : F.P) (hc : c ∈ d.roots) : ∃ r : d.Root c, vectors r = descend rank.support p c := by
  by_cases hn : c ∈ simpleRoots d.roots
  · exact ⟨p.root c hc,(descend_simple rank.support p hn).symm⟩
  obtain ⟨a,ha,hx,he⟩ := descend_some rank.support p hc hn
  have ha' := (mem_simpleRoots.mp ha).1
  have hb := rank.support.simple_reflects hd ha hc (by rintro rfl;contradiction)
  obtain ⟨s,hs⟩ := descend_root rank hd p _ hb
  rw [he,← hs]
  exact transport rank hd ha' hb hc (p.root a ha') s (DFunLike.congr_fun (d.reflection_involution a ha') c)
termination_by (d.height c).toNat
decreasing_by exact descends rank.support ha hc hx

end
end PhaseTwo.Manuscript.Parabolic
