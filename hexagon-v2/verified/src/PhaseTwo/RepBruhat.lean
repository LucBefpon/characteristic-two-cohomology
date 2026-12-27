import PhaseTwo.RepSimple

/-!
# Bruhat decomposition on algebraically closed points

The union of the double cosets indexed by normalizer representatives is
stable under the Borel and under the simple reflection representatives.
For the negative sign the rank-one Gauss identity changes the relevant
factor into a negative parameter. Generation by the signed simple groups
then gives the decomposition for every point.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def reflEquiv (d : F.Data) (a : F.P) (ha : a ∈ d.roots) : F.P ≃ₗ[ℤ] F.P :=
  LinearEquiv.ofLinearMap (d.rootReflection a) (d.rootReflection a)
    (d.reflection_involution a ha) (d.reflection_involution a ha)

def Cell (F : G.Flag) (g : G.Point K) : Prop :=
  ∃ b ∈ F.plus, ∃ n : G.Point K, ∃ w : F.P ≃ₗ[ℤ] F.P,
    F.Implements n w.toLinearMap ∧ ∃ c ∈ F.plus, g = b * n * c

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem cell_one (F : G.Flag) : Cell F 1 :=
  ⟨1,F.plus.one_mem,1,LinearEquiv.refl ℤ _,Implements.one,1,F.plus.one_mem,
    by rw [one_mul,one_mul]⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Cell.right {g z : G.Point K} (hg : Cell F g) (hz : z ∈ F.plus) :
    Cell F (g * z) := by
  obtain ⟨b,hb,n,w,hn,c,hc,rfl⟩ := hg
  exact ⟨b,hb,n,w,hn,_,F.plus.mul_mem hc hz,mul_assoc _ _ _⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem moved_root (hs : d.RootSupport) {a : F.P} (ha : a ∈ d.roots)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap) :
    w a ∈ d.roots ∨ -w a ∈ d.roots := by
  obtain ⟨ha0,v,_,hv,hw⟩ := (d.positive a).mp ha
  exact hs _ (w.map_ne_zero_iff.mpr ha0) _ ((localAdEquiv n).map_ne_zero_iff.mpr hv)
    (hn.adjoint hw)

omit [Algebra.FiniteType K A] in
theorem moved_positive {p : d.RootGroups} (hs : p.RootSpaces)
    {a : F.P} (q : F.Parameter a) {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) (ha : w a ∈ d.roots) (x : K) :
    n * q.u x * n⁻¹ ∈ F.plus := by
  have hp := hs.support.positive _ ha
  have hz := ((d.positive _).mp ha).1
  have he := (q.moved_scaled _ hn).into F.plus hs.support hz (by
    intro j hj
    apply hs.positive_generated
    change 0 < Lattice.pair _ d.twiceRho
    rw [smul_pair]
    exact mul_pos (by omega) hp) x
  rwa [q.moved_at] at he

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem gauss_cross {a : F.P} (r : d.Root a) {x : K} (hx : x ≠ 0) :
    ∃ y : K, ∃ z ∈ F.plus, r.plus.u x * r.n = r.minus.u y * z := by
  let t := (Units.mk0 x hx)⁻¹
  have ht : (↑(t⁻¹) : K) = x := by unfold t; rw [inv_inv]; rfl
  refine ⟨t,_,F.plus.mul_mem (r.positive x).1
    (F.plus.inv_mem (F.torus_plus ⟨cocharacter (d.coroot a) t,rfl⟩)),?_⟩
  rw [r.gauss,ht]
  have he : r.plus.u x * r.plus.u x = 1 := by
    rw [← r.plus.add, CharTwo.add_self_eq_zero, r.plus.zero]
  rw [← mul_assoc, mul_assoc _ (r.plus.u x) (r.plus.u x), he, mul_one, mul_inv_cancel_right]

theorem cell_simple (red : G.Reductive) (p : d.RootGroups) (hs : p.RootSpaces)
    {a : F.P} (ha : a ∈ d.roots) (hsim : a ∈ simpleRoots d.roots)
    {g : G.Point K} (hg : Cell F g) : Cell F (g * (p.root a ha).n) := by
  obtain ⟨b,hb,n,w,hn,c,hc,rfl⟩ := hg
  obtain ⟨x,z,hz,he⟩ := simple_right red p ha hsim hc
  let r := p.root a ha
  rw [mul_assoc,he,← mul_assoc]
  apply Cell.right _ hz
  have hn' : F.Implements (n * r.n) ((reflEquiv d a ha).trans w).toLinearMap :=
    hn.mul r.implements
  by_cases hx : x = 0
  · rw [hx,r.plus.zero,one_mul]
    exact ⟨b,hb,n * r.n,_,hn',1,F.plus.one_mem,by rw [mul_one,mul_assoc]⟩
  rcases moved_root hs.support ha hn with h|h
  · have hm := moved_positive hs r.plus hn h x
    refine ⟨_,F.plus.mul_mem hb hm,n * r.n,_,hn',1,F.plus.one_mem,?_⟩
    simp only [r,mul_one,mul_assoc,inv_mul_cancel_left]
  · obtain ⟨y,k,hk,he'⟩ := gauss_cross r hx
    have hm := moved_positive hs r.minus hn (by rw [map_neg]; exact h) y
    refine ⟨_,F.plus.mul_mem hb hm,n,w,hn,k,hk,?_⟩
    rw [he']
    simp only [mul_assoc,inv_mul_cancel_left]

/-- Elements whose right translations in both directions preserve the union. -/
def cellStabilizer (F : G.Flag) : Subgroup (G.Point K) where
  carrier := {x | ∀ g, Cell F g → Cell F (g*x) ∧ Cell F (g*x⁻¹)}
  one_mem' := fun g hg => by rw [inv_one,mul_one]; exact ⟨hg,hg⟩
  mul_mem' := by
    intro a b ha hb g hg
    rw [← mul_assoc,mul_inv_rev,← mul_assoc]
    exact ⟨(hb _ (ha _ hg).1).1,(ha _ (hb _ hg).2).2⟩
  inv_mem' := fun ha g hg => by rw [inv_inv]; exact (ha _ hg).symm

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem plus_stabilizes (F : G.Flag) : F.plus ≤ cellStabilizer F :=
  fun _ hx _ hg => ⟨hg.right hx,hg.right (F.plus.inv_mem hx)⟩

theorem bruhat (red : G.Reductive) (F : G.Flag) (d : F.Data) (g : G.Point K) : Cell F g := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have hs : p.RootSpaces := rank.spaces hd
  let H := cellStabilizer F
  have ht : F.T.τ.range ≤ H := F.torus_plus.trans (plus_stabilizes F)
  have hall : H = ⊤ := by
    apply LeviCheck.Position.simple_generate red d p H ht
    intro a ha hsim t
    let r := p.root a ha
    have hp (x : K) : r.plus.u x ∈ H := plus_stabilizes F (r.positive x).1
    refine ⟨hp t,?_⟩
    by_cases hz : t = 0
    · rw [hz,r.minus.zero]; exact H.one_mem
    have hn : r.n ∈ H := by
      intro x hx
      rw [r.inv]
      exact ⟨cell_simple red p hs ha hsim hx,cell_simple red p hs ha hsim hx⟩
    change r.minus.u (↑(Units.mk0 t hz) : K) ∈ H
    rw [r.gauss]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hp _) hn) (ht ⟨_,rfl⟩)) (hp _)
  have hg : g ∈ H := by rw [hall]; exact Subgroup.mem_top _
  simpa only [one_mul] using (hg 1 (cell_one F)).1

end PhaseTwo.Rep
