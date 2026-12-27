import PhaseTwo.RepHalf

/-!
# A single simple reflection at the right of a double coset

The positive parameter subgroup for the omitted root normalizes the group
contracted by the wall. This separates its factor in the unipotent radical.
The representative of the simple reflection normalizes the same contracted
group. Consequently only that one positive factor needs to be retained.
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

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem reverse_rising {r : ℕ} (T : G.Torus r) {μ : CharTwo.Lattice r}
    {g x : G.Point K} (hg : ∀ z, T.flow μ z g = g) (hx : x ∈ T.rising μ) :
    g⁻¹ * x * g ∈ T.rising μ := by
  intro a
  obtain ⟨p,hp,he⟩ := (show T.Collapses μ x from hx) ((conjugate g).pull a)
  refine ⟨p,hp.trans (Hom.counit _ _),fun z => ?_⟩
  rw [he,← Hom.point_eval,conjugate_at,map_mul,map_mul,map_inv,hg]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem parameter_fixed {a : F.P} (p : F.Parameter a) {μ : F.Y}
    (h : Lattice.pair a μ = 0) (t : K) (z : Kˣ) :
    F.T.flow μ z (p.u t) = p.u t := by
  rw [Torus.flow_eq,p.scales,character_pair,h,zpow_zero,Units.val_one,one_mul]

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem reflection_fixed {a : F.P} (r : d.Root a) {μ : F.Y}
    (h : Lattice.pair a μ = 0) (z : Kˣ) : F.T.flow μ z r.n = r.n := by
  rw [r.representative,map_mul,map_mul,parameter_fixed r.plus h,
    parameter_fixed r.minus (show Lattice.pair (-a) μ = 0 by rw [neg_pair,h,neg_zero])]

theorem wall_factor (red : G.Reductive) (p : d.RootGroups) {a : F.P}
    (ha : a ∈ d.roots) (hs : a ∈ simpleRoots d.roots) {u : G.Point K} (hu : u ∈ F.U) :
    ∃ t : K, ∃ r ∈ F.T.rising (wall d a), u = (p.root a ha).plus.u t * r := by
  have hm := p.upper hu
  clear hu
  induction hm using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨b,hb,t,rfl⟩ := hx
    by_cases he : b = a
    · subst b
      exact ⟨t,1,Subgroup.one_mem _,(mul_one _).symm⟩
    exact ⟨0,_,((p.root b hb).plus.contracted _ (wall_pos red hs hb he) t).rising,
      by rw [(p.root a ha).plus.zero,one_mul]⟩
  | one => exact ⟨0,1,Subgroup.one_mem _,by rw [(p.root a ha).plus.zero,one_mul]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨s,u,hu,rfl⟩ := ihx
    obtain ⟨t,v,hv,rfl⟩ := ihy
    let q := (p.root a ha).plus
    have hc := reverse_rising F.T (parameter_fixed q (wall_zero red hs) t) hu
    refine ⟨s+t,_,(F.T.rising _).mul_mem hc hv,?_⟩
    rw [q.add]
    simp only [q, mul_assoc, mul_inv_cancel_left]

theorem simple_right (red : G.Reductive) (p : d.RootGroups) {a : F.P}
    (ha : a ∈ d.roots) (hs : a ∈ simpleRoots d.roots) {b : G.Point K} (hb : b ∈ F.plus) :
    ∃ x : K, ∃ z ∈ F.plus, b * (p.root a ha).n =
      (p.root a ha).plus.u x * (p.root a ha).n * z := by
  let r := p.root a ha
  rw [(d.halves red).1] at hb
  obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := F.T.half_mem.mp hb
  obtain ⟨x,v,hv,rfl⟩ := wall_factor red p ha hs
    (show u ∈ F.U by rw [(d.radicals red).1]; exact hu)
  obtain ⟨s,he,_⟩ := r.implements t
  have h₁ : r.n⁻¹ * F.T.τ t * r.n ∈ F.plus := F.torus_plus ⟨s,he.symm⟩
  have h₂ := wall_half red hs (F.T.rising_half _
    (reverse_rising F.T (reflection_fixed r (wall_zero red hs)) hv))
  refine ⟨(character a t : K) * x,_,F.plus.mul_mem h₁ h₂,?_⟩
  change F.T.τ t * (r.plus.u x * v) * r.n =
    r.plus.u _ * r.n * (r.n⁻¹ * _ * r.n * (r.n⁻¹ * v * r.n))
  rw [← r.plus.scales]
  simp only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left]

end PhaseTwo.Rep
