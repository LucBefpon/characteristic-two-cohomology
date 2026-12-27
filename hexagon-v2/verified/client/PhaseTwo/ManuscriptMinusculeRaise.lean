import PhaseTwo.ManuscriptMinusculeChain

/-!
# Path independence for the minuscule weight vectors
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

variable (rank : d.RootRank) (hd : d.NoDouble) (hm : IsMinuscule d lam)
include rank hd hm

theorem Chain.raise (h : Chain p lam f μ x) (ha : a ∈ simpleRoots d.roots)
    (hμ : pair μ (d.coroot a) = -1) :
    Chain p lam f (μ+a) (G.regularL (p.root a (mem_simpleRoots.mp ha).1).n x) := by
  induction h with
  | start =>
    have := hm a (mem_simpleRoots.mp ha).1
    omega
  | @step b ν y hb hν k ih =>
    by_cases hab : a = b
    · subst b
      rw [sub_add_cancel,twice]
      exact k
    have ha' := (mem_simpleRoots.mp ha).1
    have hb' := (mem_simpleRoots.mp hb).1
    have h₁ := rank.support.subsystem.simple_obtuse ha hb hab
    have h₂ := (bounds rank.support.signed hm k.weyl ha').1
    rw [sub_pair] at hμ
    have he : pair b (d.coroot a) = 0 := by omega
    have he' := (d.pair_zero_iff hb' ha').mp he
    have hc := braid_two rank hd hb' he (p.root _ ha') (p.root _ hb')
    rw [← mul_apply_eq_comp,← map_mul,hc,map_mul,mul_apply_eq_comp,
      show ν-b+a = ν+a-b by abel]
    exact Chain.step hb (by rw [add_pair,he',add_zero,hν]) (ih (by omega))

omit rank hd [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem Chain.first (h : Chain p lam f μ x) (he : μ = lam) : x = f := by
  cases h with
  | start => rfl
  | @step b ν y hb hν k =>
    have hb' := (mem_simpleRoots.mp hb).1
    have h0 := hm b hb'
    rw [← he,sub_pair,hν,(d.reflection _ hb').1] at h0
    omega

theorem Chain.unique (h : Chain p lam f μ x) (k : Chain p lam f μ y) : x = y := by
  induction h generalizing y with
  | start => exact (k.first hm rfl).symm
  | @step a μ x ha hμ h ih =>
    have hi : pair (μ-a) (d.coroot a) = -1 := by
      rw [sub_pair,hμ,(d.reflection _ (mem_simpleRoots.mp ha).1).1]; norm_num
    have hu := k.raise rank hd hm ha hi
    rw [sub_add_cancel] at hu
    rw [ih hu,twice]

end
end PhaseTwo.ManuscriptMinuscule
