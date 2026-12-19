import CharTwo.SymbolIndexRoots

/-!
# Changing the torus chart of a fixed pair of subgroups

A different integral basis for the same embedded torus gives a
unique lattice isomorphism. The induced dual change of basis respects
the torus pairing and transports the actual coroots.
-/

namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F E : G.Flag}

structure ChartChange (F E : G.Flag) where
  positive : F.plus = E.plus
  negative : F.minus = E.minus
  e : F.P ≃ₗ[ℤ] E.P
  pull : ∀ t, E.T.τ t = F.T.τ (pullPoints K e.toLinearMap t)
  push : ∀ t, F.T.τ t = E.T.τ (pullPoints K e.symm.toLinearMap t)

namespace ChartChange

private theorem inverse [Infinite K] {f : F.P →ₗ[ℤ] E.P} {g : E.P →ₗ[ℤ] F.P}
    (hf : ∀ t, E.T.τ t = F.T.τ (pullPoints K f t))
    (hg : ∀ t, F.T.τ t = E.T.τ (pullPoints K g t)) (a : F.P) : g (f a) = a := by
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  have he : pullPoints K f (pullPoints K g t) = t :=
    F.T.injective ((hf _).symm.trans (hg t).symm)
  exact ht (by rw [← character_pull,← character_pull,he])

theorem exists_of_subgroups [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (ht : F.T.τ.range = E.T.τ.range) (hp : F.plus = E.plus) :
    Nonempty (F.ChartChange E) := by
  have hm : F.minus = E.minus :=
    F.T.opposite_unique red F.maximal F.positive F.negative E.negative F.opposite
      (by rw [hp,E.opposite,ht])
  obtain ⟨f,hf,-⟩ := F.T.laurent_map E.T.τ E.T.regular ht.ge
  obtain ⟨g,hg,-⟩ := E.T.laurent_map F.T.τ F.T.regular ht.le
  let e : F.P ≃ₗ[ℤ] E.P := LinearEquiv.ofLinearMap f g
    (LinearMap.ext (inverse (F := E) (E := F) hg hf))
    (LinearMap.ext (inverse (F := F) (E := E) hf hg))
  exact ⟨hp,hm,e,hf,hg⟩

variable (c : F.ChartChange E)

theorem unique [Infinite K] (b : F.ChartChange E) : c = b := by
  have he : c.e.toLinearMap = b.e.toLinearMap :=
    Lattice.map_unique (K := K) fun t => F.T.injective ((c.pull t).symm.trans (b.pull t))
  have ee : c.e = b.e := LinearEquiv.ext (fun a => DFunLike.congr_fun he a)
  cases c
  cases b
  simp only [ChartChange.mk.injEq] at *
  exact ee

def symm : E.ChartChange F :=
  ⟨c.positive.symm,c.negative.symm,c.e.symm,c.push,c.pull⟩

include c in
theorem torus : F.T.τ.range = E.T.τ.range := by
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,(c.push t).symm⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,(c.pull t).symm⟩

theorem character_eq (a : F.P) (g : G.Point K) : E.T.χ (c.e a) g = F.T.χ a g := by
  by_cases hg : g ∈ E.T.τ.range
  · obtain ⟨t,rfl⟩ := hg
    rw [E.T.χ_apply,c.pull,Torus.χ_apply,character_pull]
    rfl
  · have hf : g ∉ F.T.τ.range := by rwa [c.torus]
    rw [Torus.χ,Torus.χ,dite_eq_right hg,dite_eq_right hf]

theorem transposes (a : F.P) (y : F.Y) :
    Lattice.pair (c.e a) (dualMap c.e.symm.toLinearMap y) = Lattice.pair a y := by
  rw [Lattice.dual_pair]
  exact congrArg (fun b => Lattice.pair b y) (c.e.symm_apply_apply a)

theorem positive_root (a : F.P) : E.PositiveRoot (c.e a) ↔ F.PositiveRoot a := by
  constructor
  · rintro ⟨ha,v,hv,hn,hw⟩
    refine ⟨c.e.map_ne_zero_iff.mp ha,v,by rw [c.positive]; exact hv,hn,fun t => ?_⟩
    rw [c.push,hw,character_pull]
    exact congrArg (fun i => (character i t : K) • v) (c.e.symm_apply_apply a)
  · rintro ⟨ha,v,hv,hn,hw⟩
    refine ⟨c.e.map_ne_zero_iff.mpr ha,v,by rw [← c.positive]; exact hv,hn,fun t => ?_⟩
    rw [c.pull,hw,character_pull]
    rfl

theorem maps_coroot {a : F.P} {y : F.Y} (h : F.Coroot a y) :
    E.Coroot (c.e a) (dualMap c.e.symm.toLinearMap y) := by
  obtain ⟨n,hn⟩ := h.2
  refine ⟨(c.transposes a y).trans h.1,n,fun t => ?_⟩
  rw [c.pull,hn,map_mul,map_inv,character_pull,← pull_cochar,
    map_mul,map_inv,← c.push,c.pull t]
  rfl

variable (d : F.Data) (j : E.Data)

theorem root (a : F.P) : c.e a ∈ j.roots ↔ a ∈ d.roots := by
  rw [j.positive,d.positive,c.positive_root]

theorem roots : d.roots.image c.e = j.roots := by
  ext b
  obtain ⟨a,rfl⟩ := c.e.surjective b
  simp only [Finset.mem_image,c.e.injective.eq_iff,c.root d j,exists_eq_right]

include c in
theorem N : d.N = j.N := by
  rw [Data.N,Data.N,← c.roots d j,Finset.card_image_of_injective _ c.e.injective]

variable [Infinite K]

theorem coroot {a : F.P} (ha : a ∈ d.roots) :
    j.coroot (c.e a) = dualMap c.e.symm.toLinearMap (d.coroot a) :=
  (j.reflection _ ((c.root d j a).mpr ha)).unique (c.maps_coroot (d.reflection a ha))

theorem pairing {a : F.P} (ha : a ∈ d.roots) (x : F.P) :
    Lattice.pair (c.e x) (j.coroot (c.e a)) = Lattice.pair x (d.coroot a) := by
  rw [c.coroot d j ha,c.transposes]

theorem height (x : F.P) : j.height (c.e x) = d.height x := by
  rw [Data.height_sum,Data.height_sum,← c.roots d j,Finset.sum_image c.e.injective.injOn]
  exact Finset.sum_congr rfl fun _ ha => c.pairing d j ha x

theorem dominant (x : F.P) : j.Dominant (c.e x) ↔ d.Dominant x := by
  unfold Data.Dominant
  rw [← c.roots d j,Finset.forall_mem_image]
  exact forall_congr' fun a => forall_congr' fun ha => by rw [c.pairing d j ha]

end ChartChange
end
end CharTwo.AffineGroup.Flag
