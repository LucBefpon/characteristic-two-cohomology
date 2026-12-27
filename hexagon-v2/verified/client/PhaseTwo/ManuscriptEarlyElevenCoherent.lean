import PhaseTwo.ManuscriptEarlyElevenDiamond

/-! # A pinning coherent under every simple reflection between positive roots -/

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

def Coherent (p : d.RootGroups) : Prop :=
  ∀ (a : F.P) (ha : a ∈ simpleRoots d.roots) (b : F.P) (hb : b ∈ d.roots)
    (hc : d.rootReflection a b ∈ d.roots),
    move (p.root a (mem_simpleRoots.mp ha).1).n (vectors (p.root b hb)) =
      vectors (p.root _ hc)

theorem along_simple [IsDomain A] (rank : d.RootRank) (hd : d.NoDouble) (p : d.RootGroups)
    (ha : a ∈ simpleRoots d.roots) (hb : b ∈ d.roots) (hc : d.rootReflection a b ∈ d.roots) :
    move (p.root a (mem_simpleRoots.mp ha).1).n (descend rank.support p b) =
      descend rank.support p (d.rootReflection a b) := by
  have ha' := (mem_simpleRoots.mp ha).1
  let r := p.root a ha'
  have he : d.rootReflection a (d.rootReflection a b) = b :=
    DFunLike.congr_fun (d.reflection_involution a ha') b
  rcases lt_trichotomy (pair b (d.coroot a)) 0 with hx|hx|hx
  · have hna : a ≠ d.rootReflection a b := by
      intro h
      rw [← h,d.reflection_neg a ha'] at he
      exact rank.support.signed.asymmetric ha' (he.symm ▸ hb)
    have hpos : 0 < pair (d.rootReflection a b) (d.coroot a) := by
      rw [d.reflection_apply,sub_pair,smul_pair,(d.reflection a ha').1]
      omega
    rw [lowered rank hd p _ hc a ha hna hpos,he]
  · have h : d.rootReflection a b = b := by rw [d.reflection_apply,hx,zero_smul,sub_zero]
    obtain ⟨s,hs⟩ := descend_root rank hd p b hb
    rw [h,← hs]
    exact fixes_pair rank r.implements (Root.n_sq r) hb h s
  · have hna : a ≠ b := by
      intro h
      rw [← h,d.reflection_neg a ha'] at hc
      exact rank.support.signed.asymmetric ha' hc
    rw [lowered rank hd p b hb a ha hna hx,move_twice]

theorem coherent [IsDomain A] (rank : d.RootRank) (hd : d.NoDouble) :
    ∃ p : d.RootGroups, p.RootSpaces ∧ Coherent p := by
  let q := rank.rootGroups hd
  choose r hr using descend_root rank hd q
  refine ⟨rank.parameters r hd,rank.rootSpaces r hd,?_⟩
  intro a ha b hb hc
  have ha' := (mem_simpleRoots.mp ha).1
  have hn : (r a ha').n = (q.root a ha').n :=
    same_n rank.support hd ha' ((hr a ha').trans (descend_simple rank.support q ha))
  change move (r a ha').n (vectors (r b hb)) = vectors (r _ hc)
  rw [hn,hr,hr]
  exact along_simple rank hd q ha hb hc

end
end PhaseTwo.Manuscript.Parabolic
