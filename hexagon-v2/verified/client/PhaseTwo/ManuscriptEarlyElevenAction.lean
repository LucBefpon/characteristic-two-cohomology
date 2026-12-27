import PhaseTwo.ManuscriptEarlyElevenPermutes
import PhaseTwo.ManuscriptEarlyElevenCoherent

/-! # Permutation of every signed vector by every rank-one representative -/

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

open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

omit [Algebra.FiniteType K A] in
theorem simple_pair (hp : p.RootSpaces) (hd : d.NoDouble) (hu : Coherent p)
    (ha : a ∈ simpleRoots d.roots) (hb : b ∈ d.roots) :
    let g := (p.root a (mem_simpleRoots.mp ha).1).n
    let w := d.rootReflection a
    (∃ h₁ : w b ∈ d.signedRoots, localAd g (rootVec p b (positive_signed hb)) =
      rootVec p (w b) h₁) ∧
    (∃ h₂ : w (-b) ∈ d.signedRoots, localAd g (rootVec p (-b) (negative_signed hb)) =
      rootVec p (w (-b)) h₂) := by
  have ha' := (mem_simpleRoots.mp ha).1
  dsimp only
  rw [rootVec_of_pos p hb,rootVec_of_neg p hp hb,map_neg]
  by_cases he : a = b
  · subst b
    rw [d.reflection_neg a ha',neg_neg]
    obtain ⟨h₁,h₂⟩ := swap ha' (p.root a ha')
    exact ⟨⟨negative_signed ha',h₂.trans (rootVec_of_neg p hp ha').symm⟩,
      ⟨positive_signed ha',h₁.trans (rootVec_of_pos p ha').symm⟩⟩
  have hc := hp.support.simple_reflects hd ha hb he
  have hm := hu a ha b hb hc
  exact ⟨⟨positive_signed hc,(congrArg Prod.snd hm).trans (rootVec_of_pos p hc).symm⟩,
    ⟨negative_signed hc,(congrArg Prod.fst hm).trans (rootVec_of_neg p hp hc).symm⟩⟩

omit [Algebra.FiniteType K A] in
theorem simple_action (hp : p.RootSpaces) (hd : d.NoDouble) (hu : Coherent p)
    (ha : a ∈ simpleRoots d.roots) :
    Permutes p (p.root a (mem_simpleRoots.mp ha).1).n (d.rootReflection a) := by
  intro b hb
  rcases (d.mem_signedRoots _).mp hb with h|h
  · exact (simple_pair hp hd hu ha h).1
  · have e := (simple_pair hp hd hu ha h).2
    simpa only [neg_neg] using e

omit [Algebra.FiniteType K A] in
theorem all_action (hp : p.RootSpaces) (hd : d.NoDouble) (hu : Coherent p) :
    ∀ a (ha : a ∈ d.roots), Permutes p (p.root a ha).n (d.rootReflection a) := by
  apply OrbitFieldMarkedPair.propagate hp.support.subsystem hp.support hd
    (fun a ha => Permutes p (p.root a ha).n (d.rootReflection a)) (fun _ ha => simple_action hp hd hu ha)
  intro a ha b hb hc h₁ h₂
  let r := p.root a ha
  let s := p.root b hb
  let t := p.root _ hc
  have hn : r.n * s.n * r.n = t.n :=
    conjugated_n hp.support hd hc r.implements (Root.n_sq r) rfl (h₁.pair hp hb hc)
  have hm := (r.implements.mul s.implements).mul r.implements
  rw [hn] at hm
  have he := (h₁.mul h₂).mul h₁
  rw [hm.unique t.implements] at he
  change Permutes p (r.n * s.n * r.n) _ at he
  rw [hn] at he
  exact he

end
end PhaseTwo.Manuscript.Parabolic
