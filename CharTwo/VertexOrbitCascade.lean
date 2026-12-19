import CharTwo.VertexOrbitExt

/-!
# The cascade formulas and the two rows together

This includes the product and derivative defining n and X in the
manuscript. The empty root system is allowed throughout.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace Flag.Data

namespace CascadeParameters

/-- The precise sum of negative root vectors for this choice. -/
def X (r : d.CascadeParameters) : G.lie := ∑ i, r.E i

/-- The auxiliary points are the specified product and the derivative
of the specified additive curve. -/
structure Formulas (r : d.CascadeParameters) : Prop where
  representative : F.Implements r.n d.w₀.toLinearMap
  opposite : ∀ g, g ∈ F.plus ↔ r.n⁻¹ * g * r.n ∈ F.minus
  commutes : ∀ i j : d.cascade, Commute (r.root i).n (r.root j).n
  product : ∀ l : List d.cascade, l.Nodup → (∀ i, i ∈ l) →
    (l.map fun i => (r.root i).n).prod = r.n
  nonzero : d.NegativeVectors r.E
  curve : ∃ c : G.Arc K, (∀ a, c.specialize a = r.lower a) ∧
    (∀ a b, r.lower (a+b) = r.lower a * r.lower b) ∧ c.tangent = r.X ∧ c.Dilates d
  scale : ∀ z : Kˣ,
    localAd (F.T.τ (cocharacter d.η z))⁻¹ r.X = ((z : K)^2) • r.X
  torus : d.roots = ∅ → r.n = 1 ∧ r.X = 0 ∧ d.η = 0 ∧ d.D = 0

theorem formulas (r : d.CascadeParameters) (red : G.Reductive) : r.Formulas := by
  let := red.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨p,hs,he⟩ := r.extend red
  let strong := hs.support.strong p
  obtain ⟨hn,hl,hx⟩ := r.realizes he
  have hd := strong.dilates (hs.lattice rank.central)
    (hs.longestRepresentative rank.central).involutive
  refine ⟨by rw [←hn]; exact hs.longest rank.central,
    by rw [←hn]; exact hs.conjugates rank.central,?_,r.product red,r.negative red,?_,?_,?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      exact Commute.refl _
    rw [←he,←he]
    exact strong.nn _ _ hij
  · refine ⟨p.curve strong,fun a => (p.curve_at strong a).trans (hl a),?_,hx _,hd⟩
    intro a b
    rw [←hl,←hl,←hl,p.lower_add strong]
  · intro z
    rw [localAd,inv_inv,X,←hx strong]
    exact hd.scales z
  intro h
  have ht := rank.toral red h
  have empty (i : d.cascade) : False := by
    have hi := d.recursion.subset i.property
    rw [h] at hi
    exact Finset.notMem_empty _ hi
  have en := r.product red [] (List.nodup_nil) (fun i => (empty i).elim)
  exact ⟨en.symm,Finset.sum_eq_zero fun i _ => (empty i).elim,
    by rw [η,ht.cascade,Finset.sum_empty],ht.dimension d⟩

theorem orbit_ext (r : d.CascadeParameters) (red : G.Reductive)
    {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E) :
    ∃ (hn : r.n^2 = 1) (hx : G.rsq (∑ i, E i) = 0),
      d.OrbitOnExt red r.n hn (∑ i, E i) hx := by
  obtain ⟨hn,hx,h⟩ := r.orbit red hE
  exact ⟨hn,hx,h.derived red⟩

theorem manuscript (r : d.CascadeParameters) (red : G.Reductive) :
    ∃ (hn : r.n^2 = 1) (hx : G.rsq r.X = 0),
      d.OrbitAt red.smooth r.n hn r.X hx ∧ d.OrbitOnExt red r.n hn r.X hx := by
  obtain ⟨hn,hx,h⟩ := r.orbit red (r.negative red)
  exact ⟨hn,hx,h,h.derived red⟩

end CascadeParameters

/-- The full orbit comparison for each system of rank-one parameters
on the given cascade. In the last clause, X may use arbitrary nonzero
negative vectors, independently of the chosen representative n. -/
structure Orbits (d : F.Data) (red : G.Reductive) : Prop where
  existence : Nonempty d.CascadeParameters
  construction : ∀ r : d.CascadeParameters, r.Formulas
  manuscript : ∀ r : d.CascadeParameters, ∃ (hn : r.n^2 = 1) (hx : G.rsq r.X = 0),
    d.OrbitAt red.smooth r.n hn r.X hx ∧ d.OrbitOnExt red r.n hn r.X hx
  arbitrary : ∀ (r : d.CascadeParameters) (E : ↥d.cascade → G.lie),
    d.NegativeVectors E → ∃ (hn : r.n^2 = 1) (hx : G.rsq (∑ i, E i) = 0),
      d.OrbitOnExt red r.n hn (∑ i, E i) hx

theorem orbits (d : F.Data) (red : G.Reductive) : d.Orbits red :=
  ⟨d.cascadeParameters_exist red,fun r => r.formulas red,
    fun r => r.manuscript red,fun r _ => r.orbit_ext red⟩

end Flag.Data
end
end CharTwo.AffineGroup
