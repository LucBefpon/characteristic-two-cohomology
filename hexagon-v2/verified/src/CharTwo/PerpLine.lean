import CharTwo.PerpKernel

/-!
# The exceptional line in the residual law

When the root is divisible by two its negative vector survives.
When the coroot tangent vanishes it is the positive vector instead.
In the second case its brackets with the moved string centers
are boundaries. Both give a central zero-square summand.
-/
namespace CharTwo.AffineGroup.Flag.Data.DominantRoot
open CharTwo.Lattice CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {a b : F.P} {p : d.RootGroups} {x : G.lie} (g : d.DominantRoot a)
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
local notation "T" => p.operatorAt g.root
local notation "r" => p.root a g.root

structure Line (g : d.DominantRoot a) (h : p.RootSpaces) (z : G.lie) : Prop where
  kernel : z ∈ (p.operatorAt g.root).kernel
  square : G.rsq z = 0
  central : ∀ x ∈ d.flatSpace a, G.model.ad z (g.shifted h x) ∈ (p.operatorAt g.root).image
  independent : ∀ (c : K) (x : G.lie), x ∈ d.flatSpace a →
    c • z + g.shifted h x ∈ (p.operatorAt g.root).image → c = 0
  span : ∀ M : Submodule K G.lie, (p.operatorAt g.root).image ≤ M →
    (∀ x ∈ d.flatSpace a, g.shifted h x ∈ M) → z ∈ M → (p.operatorAt g.root).kernel ≤ M

include g h

theorem shifted_misses (hx : x ∈ d.flatSpace a) (he : b = a ∨ b = -a) :
    d.weightProj b (g.shifted h x) = 0 := by
  apply flat_induction hx
  · intro c v s
    apply d.weightProj_other _ (g.landing_weight h s.weight)
    unfold landing
    have hp := s.perp
    split
    · next hc =>
      rcases he with rfl|rfl
      · intro e
        have h₁ := congrArg (fun y => Lattice.pair y (d.coroot b)) e
        simp only [sub_pair,g.two,hp] at h₁
        omega
      intro e
      exact hc.ne (by rw [← sub_add_cancel c a,← e,neg_add_cancel])
    rcases he with rfl|rfl
    · intro e; rw [← e,g.two] at hp; contradiction
    intro e; rw [← e,neg_pair,g.two] at hp; contradiction
  · rw [map_zero,map_zero]
  · intro u v hu hv
    rw [map_add,map_add,hu,hv,add_zero]
  intro c u hu
  rw [map_smul,map_smul,hu,smul_zero]

theorem independent_of (he : b = a ∨ b = -a)
    (hp : ∀ y ∈ (T).image, d.weightProj b y = 0)
    {z : G.lie} (hw : F.T.Weight b z) (hn : z ≠ 0) (c : K) (x : G.lie)
    (hx : x ∈ d.flatSpace a) (hy : c • z + g.shifted h x ∈ (T).image) : c = 0 := by
  have hh := hp _ hy
  rw [map_add,map_smul,d.weightProj_same hw,g.shifted_misses h hx he,add_zero] at hh
  exact (smul_eq_zero.mp hh).resolve_right hn

include ht

theorem even_line {b : F.P} (he : a = b+b) : g.Line h (p.vectors a) where
  kernel := p.vector_kernel g.root
  square := p.vectors_square g.root
  central x hx := by
    have h₀ : G.model.ad (p.vectors a) (g.shifted h x) = 0 := g.shifted_flat h hx
    rw [h₀]; exact Submodule.zero_mem _
  independent := by
    apply g.independent_of h (Or.inr rfl) _ (p.vectors_weight g.root) (h.vector_ne g.root)
    rintro _ ⟨y,rfl⟩
    have hz := d.weightProj_ad (p.vectors_weight g.root) 0 y
    rw [add_zero] at hz
    exact hz.trans ((h.toral_kernel g.root (ht _ (d.weightProj_weight _ _))).mpr
      (even_vanish he (ht _ (d.weightProj_weight _ _))))
  span _ hi hf hm := g.centralizer_span h ht hi hf hm (fun e => (g.even_coroot p he e).elim)

theorem absent_line {v : F.Y} (hv : Lattice.pair a v = 1) (he : (r).corootTangent = 0) :
    g.Line h (r).plus.vector where
  kernel := by
    change G.model.ad (p.vectors a) _ = _
    rw [p.vectors_eq g.root,Root.coroot_bracket _ g.root,he]
  square := (r).plus.vector_square
  central _ hx := g.shifted_upper h hx
  independent := by
    apply g.independent_of h (Or.inl rfl) _ (r).plus.vector_weight (h.plus_nonzero g.root)
    rintro _ ⟨y,rfl⟩
    have hz := d.weightProj_ad (p.vectors_weight g.root) (a+a) y
    rw [neg_add_cancel_left,g.outside (d.weightProj_weight (a+a) y)
      (by rw [add_pair,g.two];decide),map_zero] at hz
    exact hz
  span _ hi hf hm := g.centralizer_span h ht hi hf (hi (g.primitive_vector p hv)) (fun _ => hm)

end
end CharTwo.AffineGroup.Flag.Data.DominantRoot
