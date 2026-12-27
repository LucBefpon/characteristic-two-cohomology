import PhaseTwo.ManuscriptMinusculeRay

/-!
# Normalization of a length-one root string on both sides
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

variable (red : G.Reductive) (hm : IsMinuscule d lam)
    (hx : x ∈ d.inducedSpace lam) (hw : x ∈ d.weights.eig G.regularL μ)

include red hm

theorem positive (ha : a ∈ d.roots) : Direction d lam a (d.coroot a) :=
  ⟨(d.reflection _ ha).1, fun _ h => (bounds (d.index_geometry red).1.signed hm h ha).2⟩

theorem negative (ha : a ∈ d.roots) : Direction d lam (-a) (-d.coroot a) := by
  refine ⟨?_,fun ν h => ?_⟩
  · rw [Torus.reverse_pair,neg_pair,neg_neg,(d.reflection _ ha).1]
  have := (bounds (d.index_geometry red).1.signed hm h ha).1
  rw [Torus.reverse_pair]
  omega

include hx hw

theorem fixed {η : F.Y} (q : F.Parameter b) (hb : Direction d lam b η)
    (hμ : 0 ≤ pair μ η) (z : K) : G.regularL (q.u z) x = x := by
  rw [short red hm hx hw q hb (by omega),over red hm hx q hb 1 (by omega),
    smul_zero,add_zero]

theorem neutral (r : d.Root a) (ha : a ∈ d.roots) (hμ : pair μ (d.coroot a) = 0) :
    G.regularL r.n x = x := by
  have h₁ := fixed red hm hx hw r.plus (positive red hm ha) hμ.ge 1
  have h₂ := fixed red hm hx hw r.minus (negative red hm ha)
    (by rw [Torus.reverse_pair,hμ,neg_zero]) 1
  rw [r.representative,map_mul,mul_apply_eq_comp,h₁,map_mul,mul_apply_eq_comp,h₂,h₁]

theorem lower_one (r : d.Root a) (ha : a ∈ d.roots) (hμ : pair μ (d.coroot a) = 1)
    (t : K) : G.regularL (r.minus.u t) x = x + t • G.regularL r.n x := by
  have hu := positive red hm ha
  have hl := negative red hm ha
  have hw' : G.regularL r.n x ∈ d.weights.eig G.regularL (μ-a) := by
    have := r.implements.weight hw
    rwa [d.reflection_apply,hμ,one_smul] at this
  have he : pair (μ-a) (d.coroot a) = -1 := by
    rw [sub_pair,hμ,hu.self]; norm_num
  have hq : -1 ≤ pair μ (-d.coroot a) := by rw [Torus.reverse_pair,hμ]
  have h₁ := fixed red hm hx hw r.plus hu (by omega) 1
  have h₂ := short red hm (d.inducedSpace_stable lam _ _ hx) hw' r.plus hu he.ge 1
  have h₃ : G.regularL (r.minus.u 1) x =
      G.regularL (r.plus.u 1) (G.regularL r.n x) := by
    rw [r.gauss_one,map_mul,mul_apply_eq_comp,h₁,map_mul,mul_apply_eq_comp]
  have h₄ := congrArg (d.regular_split.proj (μ-a)) (h₃.trans h₂)
  have hn : μ-a ≠ μ := by
    intro h
    have ht := congrArg (fun v => pair v (d.coroot a)) h
    change pair (μ-a) (d.coroot a) = pair μ (d.coroot a) at ht
    rw [sub_pair,hu.self] at ht
    omega
  have h₅ : ray (μ-a) a 1 = μ := by simp [ray]
  rw [one_smul,Flag.Path.Scaled.component,h₅,map_add,d.regular_split.proj_same hw',
    d.regular_split.proj_other hn (d.regular_split.weight_proj _ _),add_zero] at h₄
  have h₆ : ray μ (-a) 1 = μ-a := by simp [ray,sub_eq_add_neg]
  rw [short red hm hx hw r.minus hl hq,Flag.Path.Scaled.component,h₆,r.minus.path_at,h₄]

end
end PhaseTwo.ManuscriptMinuscule
