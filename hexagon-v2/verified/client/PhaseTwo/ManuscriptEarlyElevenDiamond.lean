import PhaseTwo.ManuscriptEarlyElevenSquare
import PhaseTwo.ManuscriptEarlyElevenTriple
import PhaseTwo.ManuscriptEarlyElevenAdjacent

/-! # Independence of descent for the rank-one pinning -/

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

theorem diamond (rank : d.RootRank) (hd : d.NoDouble) (p : d.RootGroups)
    (ha : a ∈ simpleRoots d.roots) (hb : b ∈ simpleRoots d.roots)
    (hc : c ∈ d.roots) (hna : a ≠ c) (hnb : b ≠ c)
    (hx : 0 < pair c (d.coroot a)) (hy : 0 < pair c (d.coroot b))
    (ih : ∀ z, z ∈ d.roots → (d.height z).toNat < (d.height c).toNat →
      Lowered rank.support p z) :
    move (p.root a (mem_simpleRoots.mp ha).1).n (descend rank.support p (d.rootReflection a c)) =
    move (p.root b (mem_simpleRoots.mp hb).1).n (descend rank.support p (d.rootReflection b c)) := by
  by_cases hab : a = b
  · subst b;rfl
  have ha' := (mem_simpleRoots.mp ha).1
  have hb' := (mem_simpleRoots.mp hb).1
  by_cases hu : pair b (d.coroot a) = 0
  · exact orthogonal_steps rank hd p ha hb hc hna hnb hx hy hu
      ((d.pair_zero_iff hb' ha').mp hu) ih
  have hv := mt (d.pair_zero_iff hb' ha').mpr hu
  obtain ⟨he,h₁,h₂⟩ := adjacent ha' hb' hc hx hy
    (lt_of_le_of_ne (rank.support.subsystem.simple_obtuse ha hb hab) hu)
    (lt_of_le_of_ne (rank.support.subsystem.simple_obtuse hb ha (Ne.symm hab)) hv)
  have h₃ : d.rootReflection a c = b := by
    rw [he,d.reflection_apply,add_pair,(d.reflection a ha').1,h₁,
      show (2:ℤ)+(-1)=1 by decide,one_smul,add_sub_cancel_left]
  have h₄ : d.rootReflection b c = a := by
    rw [he,d.reflection_apply,add_pair,(d.reflection b hb').1,h₂,
      show (-1:ℤ)+2=1 by decide,one_smul,add_sub_cancel_right]
  rw [h₃,h₄,descend_simple _ _ hb,descend_simple _ _ ha]
  exact pair_interchange rank.support hd ha hb h₁ h₂ _ _

theorem lowered (rank : d.RootRank) (hd : d.NoDouble) (p : d.RootGroups)
    (c : F.P) (hc : c ∈ d.roots) : Lowered rank.support p c := by
  intro b hb hnb hy
  have hn : c ∉ simpleRoots d.roots := fun h =>
    hy.not_ge (rank.support.subsystem.simple_obtuse hb h hnb)
  obtain ⟨a,ha,hx,he⟩ := descend_some rank.support p hc hn
  exact he.trans (diamond rank hd p ha hb hc (by rintro rfl;contradiction)
    hnb hx hy (fun z hz _ => lowered rank hd p z hz))
termination_by (d.height c).toNat
decreasing_by assumption

end
end PhaseTwo.Manuscript.Parabolic
