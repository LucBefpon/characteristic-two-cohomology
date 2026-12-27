import PhaseTwo.ManuscriptMinusculeRaise

/-!
# Transport by every Chevalley representative and the long element
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c μ lam ν : F.P} {x y f : A}

open CharTwo.ExtensionA204.IntegrationDischarge

structure Pinned (p : d.RootGroups) : Prop where
  red : G.Reductive
  rank : d.RootRank
  nd : d.NoDouble
  spaces : p.RootSpaces
  coherent : Coherent p

theorem pinned (red : G.Reductive) (d : F.Data) : ∃ p : d.RootGroups, Pinned p := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨p,hp,hc⟩ := coherent rank hd
  exact ⟨p,red,rank,hd,hp,hc⟩

def cascade (p : d.RootGroups) : d.CascadeParameters := ⟨p.member⟩

open CharTwo.Extension.Rigidity
variable (hp : Pinned p) (hm : IsMinuscule d lam) (hf : F.Minor lam f)

include hp hm hf

theorem Chain.simple (h : Chain p lam f μ x) (ha : a ∈ simpleRoots d.roots) :
    Chain p lam f (d.rootReflection a μ)
      (G.regularL (p.root a (mem_simpleRoots.mp ha).1).n x) := by
  have ha' := (mem_simpleRoots.mp ha).1
  have hb := bounds hp.rank.support.signed hm h.weyl ha'
  rw [d.reflection_apply]
  rcases show pair μ (d.coroot a) = -1 ∨ pair μ (d.coroot a) = 0 ∨
      pair μ (d.coroot a) = 1 by omega with e|e|e
  · rw [e,neg_one_smul,sub_neg_eq_add]
    exact h.raise hp.rank hp.nd hm ha e
  · obtain ⟨hi,hw⟩ := h.weight hp.red hm hf
    rw [e,zero_smul,sub_zero,neutral hp.red hm hi hw _ ha' e]
    exact h
  rw [e,one_smul]
  exact Chain.step ha e h

theorem Chain.reflect (h : Chain p lam f μ x) (ha : a ∈ d.roots) :
    Chain p lam f (d.rootReflection a μ) (G.regularL (p.root a ha).n x) := by
  have hall : ∀ b (hb : b ∈ d.roots), ∀ {ν y}, Chain p lam f ν y →
      Chain p lam f (d.rootReflection b ν) (G.regularL (p.root b hb).n y) := by
    apply OrbitFieldMarkedPair.propagate hp.spaces.support.subsystem hp.spaces.support hp.nd
      (fun b hb => ∀ {ν y}, Chain p lam f ν y →
        Chain p lam f (d.rootReflection b ν) (G.regularL (p.root b hb).n y))
      (fun _ hb _ _ h => h.simple hp hm hf hb)
    intro b hb c hc he h₁ h₂ ν y hy
    let r := p.root b hb
    let s := p.root c hc
    let t := p.root _ he
    have hn : r.n * s.n * r.n = t.n :=
      conjugated_n hp.spaces.support hp.nd he r.implements (Root.n_sq r) rfl
        ((all_action hp.spaces hp.nd hp.coherent b hb).pair hp.spaces hc he)
    have h₃ := (r.implements.mul s.implements).mul r.implements
    rw [hn] at h₃
    have hw := h₃.unique t.implements
    change Chain p lam f _ (G.regularL t.n y)
    rw [← hw,← hn,map_mul,mul_apply_eq_comp,map_mul,mul_apply_eq_comp,
      mul_apply_eq_comp,mul_apply_eq_comp]
    exact h₁ (h₂ (h₁ hy))
  exact hall a ha h

theorem Chain.long (h : Chain p lam f μ x) :
    Chain p lam f (d.w₀ μ) (G.regularL (cascade p).n x) := by
  have hw : d.cascadeAction = d.w₀.toLinearMap :=
    p.implements.unique ((cascade p).formulas hp.red).representative
  suffices hs : ∀ l, Chain p lam f (d.actionList l μ) (G.regularL (p.nList l) x) by
    have he := hs d.order
    change Chain p lam f (d.cascadeAction μ) _ at he
    rw [hw] at he
    exact he
  intro l
  induction l with
  | nil =>
    rw [RootGroups.nList,List.map_nil,List.prod_nil,map_one,one_apply_eq_self]
    exact h
  | cons i l ih =>
    rw [RootGroups.nList,List.map_cons,List.prod_cons,map_mul,mul_apply_eq_comp]
    exact ih.reflect hp hm hf (d.recursion.subset i.property)

end
end PhaseTwo.ManuscriptMinuscule
