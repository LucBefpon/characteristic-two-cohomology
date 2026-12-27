import AstraSprint.Shift52

/-!
# Single-reflection correction via one root subgroup

Apply the opposite root subgroup to the whole shifted representative.
Its quadratic coefficient supplies the upper root direction and all
upper ends at the same time. All computations are in the ambient Lie
algebra. The uniform grade bound includes the four-term strings.
-/

namespace CharTwo.Hexagon.Shift52
noncomputable section
open CharTwo.Lattice CharTwo.Local AffineGroup AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b c : F.P} {x y : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces)

local notation "θ" => g.shifted h
local notation "r₀" => p.root a g.root
local notation "H" => Root.corootTangent (p.root a g.root)

def centers (d : F.Data) (a : F.P) : Submodule K G.lie :=
  Submodule.span K {v | ∃ b, d.StringCenter a b ∧ F.T.Weight b v}

include g h

theorem centers_pair (hx : x ∈ centers d a) (hy : y ∈ centers d a) :
    G.model.ad x y ∈ K ∙ H := by
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul _ _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi
  | mem v hv =>
    obtain ⟨b, hb, hw⟩ := hv
    rw [G.model.ad_symm]
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
    | smul _ _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi
    | mem u hu =>
      obtain ⟨c, hc, hu⟩ := hu
      exact middle_bracket g h ⟨hw,hb.perp,Or.inl (hb.signed g)⟩
        ⟨hu,hc.perp,Or.inl (hc.signed g)⟩ hb hc

theorem centers_square (hx : x ∈ centers d a) : G.rsq x ∈ K ∙ H := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b, hb, hw⟩ := hv
    rw [h.signed_square (hb.signed g) hw]
    exact Submodule.zero_mem _
  | zero =>
    rw [show G.rsq 0 = 0 from Subtype.ext (show (0 : G.Dual)*0 = 0 from mul_zero _)]
    exact Submodule.zero_mem _
  | add u v hu hv hi hj =>
    rw [← G.model_rsq, G.model.squareMap_add, G.model_rsq, G.model_rsq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hi hj) (centers_pair g h hu hv)
  | smul k v _ hi =>
    rw [← G.model_rsq, G.model.squareMap_smul, G.model_rsq]
    exact Submodule.smul_mem _ _ hi

omit h in
theorem centers_central (p : d.RootGroups) (hx : x ∈ centers d a) :
    G.model.ad (p.root a g.root).corootTangent x = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b, hb, hw⟩ := hv
    exact (p.root a g.root).coroot_orthogonal hb.perp hw
  | zero => rw [map_zero]
  | add u v _ _ hi hj => rw [map_add,hi,hj,add_zero]
  | smul k v _ hi => rw [map_smul,hi,smul_zero]

theorem raised_centers (hx : x ∈ d.flatSpace a) :
    G.model.ad (r₀).plus.vector (θ x) ∈ centers d a := by
  apply flat_induction hx
  · intro b v s
    by_cases hc : d.StringCenter a b
    · have hw := (r₀).plus.vector_weight.ad (g.shifted_weight h hc s.weight)
      rw [add_sub_cancel] at hw
      exact Submodule.subset_span ⟨b,hc,hw⟩
    rw [g.unchanged h hc s.weight,G.model.ad_symm,g.slice_upper s hc]
    exact Submodule.zero_mem _
  · rw [map_zero,map_zero]; exact Submodule.zero_mem _
  · intro u v hu hv
    rw [map_add,map_add]; exact Submodule.add_mem _ hu hv
  intro k v hv
  rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ hv

/-- The coefficient that becomes the unit denominator in the slice. -/
theorem raised_square (k : K) (hx : x ∈ d.flatSpace a) :
    G.rsq (G.model.ad (r₀).plus.vector (k • p.vectors a + θ x)) ∈ K ∙ H := by
  have hu := raised_centers g h hx
  rw [map_add, map_smul, p.vectors_eq g.root, G.model.ad_symm _ (r₀).minus.vector,
    Root.coroot_bracket _ g.root, ← G.model_rsq, G.model.squareMap_add, G.model.ad_symm (k • H),
    map_smul, G.model.ad_symm _ H, centers_central g p hu, smul_zero, add_zero,
    G.model.squareMap_smul, G.model_rsq, Root.coroot_square, G.model_rsq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (centers_square g h hu)

theorem shifted_central (hx : x ∈ d.flatSpace a) : G.model.ad H (θ x) = 0 := by
  have hm := (p.operatorAt g.root).image_le (g.shifted_upper h hx)
  change G.model.ad (p.vectors a) (G.model.ad (r₀).plus.vector (θ x)) = 0 at hm
  have hk : G.model.ad (p.vectors a) (θ x) = 0 := g.shifted_flat h hx
  rw [G.model.ad_ad, hk, map_zero, add_zero, p.vectors_eq g.root, Root.coroot_bracket _ g.root] at hm
  exact hm

omit h g in
def top (r : d.Root a) : G.lie →ₗ[K] G.lie :=
  localAd (r.plus.u 1) - LinearMap.id - G.model.ad r.plus.vector

omit h g in
def Quadratic (r : d.Root a) (x : G.lie) : Prop :=
  ∀ t : K, localAd (r.plus.u t) x =
    x + t • G.model.ad r.plus.vector x + t^2 • top r x

omit h in
theorem expansion (r : d.Root a) (hw : F.T.Weight b x)
    (hp : -2 ≤ Lattice.pair b (d.coroot a)) (t : K) :
    localAd (r.plus.u t) x = x + t • G.model.ad r.plus.vector x + t^2 • r.plus.term x 2 := by
  obtain ⟨N,hN,he⟩ := r.plus.expansion_large x 3
  rw [he,← Finset.sum_subset (Finset.range_mono hN) (fun i _ hi => ?_)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
      r.plus.term_zero, pow_one, r.plus.term_one, G.model.ad_symm x r.plus.vector]
  · have hi' := Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)
    have hz := g.outside (r.plus.term_weight hw i)
      (by rw [add_pair,smul_pair,g.two]; omega)
    rw [hz,smul_zero]

omit h in
theorem top_eq (r : d.Root a) (hw : F.T.Weight b x)
    (hp : -2 ≤ Lattice.pair b (d.coroot a)) : top r x = r.plus.term x 2 := by
  change localAd (r.plus.u 1) x - x - G.model.ad r.plus.vector x = _
  rw [expansion g r hw hp,one_pow,one_smul,one_smul,add_assoc,add_sub_cancel_left,
    add_sub_cancel_left]

omit h in
theorem quadratic_weight (r : d.Root a) (hw : F.T.Weight b x)
    (hp : -2 ≤ Lattice.pair b (d.coroot a)) : Quadratic r x := by
  intro t
  rw [top_eq g r hw hp]
  exact expansion g r hw hp t

omit h in
theorem top_coroot (r : d.Root a) : top r r.corootTangent = 0 := by
  have hw := F.T.tangent_weight_zero r.coroot_mem
  rw [top_eq g r hw (by rw [zero_pair]; decide)]
  exact g.outside (r.plus.term_weight hw 2) (by rw [add_pair,zero_pair,smul_pair,g.two]; decide)

omit h in
theorem top_upper (r : d.Root a) : F.T.Weight a (top r r.minus.vector) := by
  rw [top_eq g r r.minus.vector_weight (by rw [neg_pair,g.two])]
  have hw := r.plus.term_weight r.minus.vector_weight 2
  rw [Nat.cast_ofNat, show (2:ℤ) = 1+1 from rfl,add_smul,one_smul,← add_assoc,
    neg_add_cancel,zero_add] at hw
  exact hw

omit g h in
theorem Quadratic.add {r : d.Root a} (hx : Quadratic r x) (hy : Quadratic r y) :
    Quadratic r (x+y) := by
  intro t
  rw [map_add,hx t,hy t,map_add,map_add,smul_add,smul_add]
  abel

omit g h in
theorem Quadratic.smul {r : d.Root a} (hx : Quadratic r x) (k : K) :
    Quadratic r (k • x) := by
  intro t
  rw [map_smul,hx t,map_smul,map_smul,smul_add,smul_add,smul_comm k t,smul_comm k (t^2)]

theorem quadratic_shifted (hx : x ∈ d.flatSpace a) : Quadratic (r₀) (θ x) := by
  apply flat_induction hx
  · intro b v s
    apply quadratic_weight g _ (g.landing_weight h s.weight)
    unfold landing
    split
    · rw [sub_pair, s.perp, g.two]; decide
    rw [s.perp]; decide
  · intro t
    simp only [map_zero,smul_zero,add_zero]
  · intro u v hu hv
    rw [map_add]; exact hu.add hv
  intro k u hu
  rw [map_smul]; exact hu.smul k

theorem quadratic_lower (k : K) (hx : x ∈ d.flatSpace a) :
    Quadratic (r₀) (k • p.vectors a + θ x) :=
  ((quadratic_weight g _ (p.vectors_weight g.root)
    (by rw [neg_pair,g.two])).smul k).add (quadratic_shifted g h hx)

/-- If the coroot vanishes, the surviving upper tangent is still nonzero. -/
theorem top_nonzero (hh : H = 0) : top (r₀) (p.vectors a) ≠ 0 := by
  intro hz
  have hw := p.vectors_weight g.root
  have hq := quadratic_weight g (r₀) hw (by rw [neg_pair,g.two]) 1
  have hc : G.model.ad (r₀).plus.vector (p.vectors a) = 0 := by
    rw [G.model.ad_symm, p.vectors_eq g.root, Root.coroot_bracket _ g.root, hh]
  rw [hz, hc, smul_zero, smul_zero, add_zero, add_zero] at hq
  have hm : localAd ((r₀).minus.u 1) (p.vectors a) = p.vectors a := by
    apply (r₀).minus.fixed_of_terms
    intro n hn
    exact g.outside ((r₀).minus.term_weight hw n)
      (by rw [add_pair,smul_pair,neg_pair,g.two]; omega)
  have hn : localAd (r₀).n (p.vectors a) = p.vectors a := by
    rw [(r₀).representative,localAd_mul,localAd_mul,hq,hm,hq]
  have ht := (r₀).implements.adjoint hw
  rw [hn,map_neg,d.reflection_neg _ g.root,neg_neg] at ht
  have he := congrArg (fun u => Lattice.pair u (d.coroot a)) (ht.unique hw (h.vector_ne g.root))
  rw [neg_pair, g.two] at he
  contradiction

end
end CharTwo.Hexagon.Shift52

#print axioms CharTwo.Hexagon.Shift52.raised_square
#print axioms CharTwo.Hexagon.Shift52.shifted_central
#print axioms CharTwo.Hexagon.Shift52.quadratic_lower
#print axioms CharTwo.Hexagon.Shift52.top_nonzero
