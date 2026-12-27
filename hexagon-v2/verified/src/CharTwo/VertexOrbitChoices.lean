import CharTwo.VertexOrbitArc

/-!
# Arbitrary rank-one choices on the cascade

Only the selected roots have to be parametrized. We fill in all other
roots by existence and prove the generation and weight-space properties
for that extension. In the Lie row the negative vectors can even be
chosen independently of the parameters in the group row.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace Flag.Data

/-- A pair of regular additive root parametrizations with the rank-one
Gauss identity, for each cascade root. -/
structure CascadeParameters (d : F.Data) where
  root : ∀ i : d.cascade, d.Root i.val

/-- Each term is nonzero and lies in the prescribed negative root line. -/
def NegativeVectors (d : F.Data) (E : ↥d.cascade → G.lie) : Prop :=
  ∀ i, E i ≠ 0 ∧ F.T.Weight (-i.val) (E i)

theorem cascadeParameters_exist (d : F.Data) (red : G.Reductive) :
    Nonempty d.CascadeParameters := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  exact ⟨⟨fun i => rank.choices hr i.val (d.recursion.subset i.property)⟩⟩

namespace CascadeParameters
variable (r : d.CascadeParameters)

/-- Product of the standard rank-one representatives. -/
def n : G.Point K := (d.order.map fun i => (r.root i).n).prod

/-- The derivative at zero of each chosen negative parameter at unit tangent. -/
def E (i : d.cascade) : G.lie := (r.root i).minus.vector

/-- The polynomial family in the manuscript, evaluated at a scalar. -/
def lower (a : K) : G.Point K := (d.order.map fun i => (r.root i).minus.u a).prod

theorem extend (red : G.Reductive) :
    ∃ p : d.RootGroups, p.RootSpaces ∧ ∀ i, p.member i = r.root i := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let f (a : F.P) (ha : a ∈ d.roots) : d.Root a :=
    if hi : a ∈ d.cascade then r.root ⟨a,hi⟩ else rank.choices hr a ha
  refine ⟨rank.parameters f hr,rank.rootSpaces f hr,?_⟩
  intro i
  change f i.val _ = _
  exact dite_eq_left i.property

theorem negative (red : G.Reductive) : d.NegativeVectors r.E := by
  obtain ⟨p,hs,he⟩ := r.extend red
  intro i
  rw [E,←he]
  exact ⟨hs.minus_nonzero (d.recursion.subset i.property),Parameter.vector_weight _⟩

theorem product (red : G.Reductive) (l : List d.cascade) (hn : l.Nodup) (ha : ∀ i, i ∈ l) :
    (l.map fun i => (r.root i).n).prod = r.n := by
  obtain ⟨p,hs,he⟩ := r.extend red
  have perm : l.Perm d.order :=
    (List.perm_ext_iff_of_nodup hn (d.ordered_nodup d.ordered)).mpr
      fun i => iff_of_true (ha i) (d.order_mem i)
  apply (perm.map (fun i => (r.root i).n)).prod_eq'
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (show l.Pairwise (· ≠ ·) from hn)
  intro i j hij
  rw [←he,←he]
  exact (hs.support.strong p).nn _ _ hij

omit [Algebra.FiniteType K A] in
theorem realizes {p : d.RootGroups} (he : ∀ i, p.member i = r.root i) :
    p.n = r.n ∧ (∀ a, p.lowerProduct a = r.lower a) ∧
    (∀ h : p.Strong, (p.curve h).tangent = ∑ i, r.E i) := by
  refine ⟨by simp only [RootGroups.n,RootGroups.nList,n,he],
    fun _ => by simp only [RootGroups.lowerProduct,lower,he],?_⟩
  intro h
  rw [←p.tangent_sum h,←Finset.sum_attach d.cascade p.vectors,Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E,←he]
  exact p.vectors_eq (d.recursion.subset i.property)

end CascadeParameters

omit [Algebra.FiniteType K A] in
theorem NegativeVectors.translate {E : ↥d.cascade → G.lie} (h : d.NegativeVectors E)
    {p : d.RootGroups} (hs : p.RootSpaces) (strong : p.Strong) :
    ∃ t : TorusPoints K F.rank, localAd (F.T.τ t) (p.curve strong).tangent = ∑ i, E i := by
  have he (i : d.cascade) : ∃ c : Kˣ, (c : K) • p.vectors i.val = E i := by
    have hi := d.recursion.subset i.property
    obtain ⟨k,hk⟩ := hs.minus _ hi _ (h i).2
    have hn : k ≠ 0 := fun hz => (h i).1 (by rw [hk,hz,zero_smul])
    exact ⟨Units.mk0 k hn,by rw [p.vectors_eq hi]; exact hk.symm⟩
  choose c hc using he
  let b (a : F.P) := if ha : a ∈ d.cascade then c ⟨a,ha⟩ else 1
  obtain ⟨t,ht⟩ := (p.cascadeVector strong).translate b
  refine ⟨t,ht.trans ?_⟩
  rw [←Finset.sum_attach d.cascade (fun a => (b a : K) • p.vectors a),Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [b,dite_eq_left i.property]
  exact hc i

end Flag.Data
end
end CharTwo.AffineGroup
