import PhaseTwo.ManuscriptEarlyElevenDescent
import PhaseTwo.ManuscriptEarlyElevenEven

/-! # Commuting descents agree on both vectors -/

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

def Lowered (hs : d.RootSupport) (p : d.RootGroups) (c : F.P) : Prop :=
  ∀ a, ∀ ha : a ∈ simpleRoots d.roots, a ≠ c → 0 < pair c (d.coroot a) →
    descend hs p c = move (p.root a (mem_simpleRoots.mp ha).1).n
      (descend hs p (d.rootReflection a c))

omit [Algebra.FiniteType K A] in
theorem cross_step (hs : d.RootSupport) (hd : d.NoDouble) (p : d.RootGroups)
    (ha : a ∈ simpleRoots d.roots) (hb : b ∈ simpleRoots d.roots)
    (hc : c ∈ d.roots) (hne : a ≠ c)
    (hx : 0 < pair c (d.coroot a)) (hy : 0 < pair c (d.coroot b))
    (hu : pair b (d.coroot a) = 0) (hv : pair a (d.coroot b) = 0)
    (ih : ∀ z, z ∈ d.roots → (d.height z).toNat < (d.height c).toNat → Lowered hs p z) :
    descend hs p (d.rootReflection a c) = move (p.root b (mem_simpleRoots.mp hb).1).n
      (descend hs p (d.rootReflection b (d.rootReflection a c))) := by
  apply ih _ (hs.simple_reflects hd ha hc hne) (descends hs ha hc hx) _ hb
  · intro he
    rw [he,d.reflection_apply,sub_pair,smul_pair,(d.reflection a (mem_simpleRoots.mp ha).1).1] at hu
    omega
  · rw [d.reflection_apply,sub_pair,smul_pair,hv,mul_zero,sub_zero]
    exact hy

theorem orthogonal_steps (rank : d.RootRank) (hd : d.NoDouble) (p : d.RootGroups)
    (ha : a ∈ simpleRoots d.roots) (hb : b ∈ simpleRoots d.roots)
    (hc : c ∈ d.roots) (hna : a ≠ c) (hnb : b ≠ c)
    (hx : 0 < pair c (d.coroot a)) (hy : 0 < pair c (d.coroot b))
    (hu : pair b (d.coroot a) = 0) (hv : pair a (d.coroot b) = 0)
    (ih : ∀ z, z ∈ d.roots → (d.height z).toNat < (d.height c).toNat →
      Lowered rank.support p z) :
    move (p.root a (mem_simpleRoots.mp ha).1).n (descend rank.support p (d.rootReflection a c)) =
    move (p.root b (mem_simpleRoots.mp hb).1).n (descend rank.support p (d.rootReflection b c)) := by
  let r := p.root a (mem_simpleRoots.mp ha).1
  let s := p.root b (mem_simpleRoots.mp hb).1
  have hcomm := braid_two rank hd (mem_simpleRoots.mp hb).1 hu r s
  have he : d.rootReflection b (d.rootReflection a c) = d.rootReflection a (d.rootReflection b c) :=
    DFunLike.congr_fun ((s.implements.mul r.implements).unique
      (hcomm ▸ (r.implements.mul s.implements) : F.Implements (s.n * r.n)
          (d.rootReflection a * d.rootReflection b))) c
  rw [cross_step rank.support hd p ha hb hc hna hx hy hu hv ih,
    cross_step rank.support hd p hb ha hc hnb hy hx hv hu ih,
    ← move_mul,← move_mul,he,hcomm]

end
end PhaseTwo.Manuscript.Parabolic
