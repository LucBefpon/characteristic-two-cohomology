import CharTwo.SymbolNormalizerMetric

/-!
# A flag orbit and its torus-fixed lines

The projective geometric property used here asks that a torus-fixed
limit be a normalizer translate of the distinguished line. Its
consequences are expressed with the integral form on the actual
character lattice.
-/
namespace CharTwo.AffineGroup.Flag
open Point CharTwo.Lattice Symbol Polynomial Path Path.Scaled
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {π : Action K (G.Point K) V} {i j a : F.P} {x y : V} {P : G.Point K[X]}

theorem Implements.eigen {g : G.Point K} {w : Module.End ℤ F.P}
    (hg : F.Implements g w) (hx : x ∈ d.weights.eig π i) :
    π g x ∈ d.weights.eig π (w i) := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu,he⟩ := hg t
  have ht : F.T.τ t * g = g * F.T.τ u := by
    rw [← hu,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  rw [← mul_apply_eq_comp,← map_mul,ht,map_mul,mul_apply_eq_comp,hx _ ⟨u,rfl⟩,map_smul]
  change F.T.χ i (F.T.τ u) • _ = F.T.χ (w i) (F.T.τ t) • _
  rw [F.T.χ_apply,F.T.χ_apply,he]

namespace Data

structure ExtremeOrbit (d : F.Data) (π : Action K (G.Point K) V) (i : F.P) (x : V) : Prop where
  split : d.weights.Split π
  regular : RegularCoefficients π
  nonzero : x ≠ 0
  weight : x ∈ d.weights.eig π i
  stabilizer : ∀ P : G.Point K[X], specializeAt 0 P = 1 →
    (∀ t, π (specializeAt t P) x = x) → ∀ t, specializeAt t P ∈ F.plus
  fixed : ∀ j, ∀ y ∈ d.weights.eig π j, y ≠ 0 → OrbitLimit π x y →
    ∃ (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P) (c : K),
      F.Implements g w.toLinearMap ∧ F.Implements g⁻¹ w.symm.toLinearMap ∧ y = c • π g x

namespace ExtremeOrbit
variable (H : d.ExtremeOrbit π i x) {m : ℕ}
include H

theorem norm (hy : y ∈ d.weights.eig π j) (hn : y ≠ 0) (hl : OrbitLimit π x y) :
    F.normalPair j j = F.normalPair i i := by
  obtain ⟨g,w,c,hg,_,rfl⟩ := H.fixed _ _ hy hn hl
  have he : j = w i := by
    by_contra he
    apply hn
    rw [← H.split.proj_same hy]
    exact H.split.proj_other he ((d.weights.eig π (w i)).smul_mem _ (hg.eigen H.weight))
  rw [he]
  exact F.normalPair_invariant hg _ _

theorem top_norm (h : Scaled F a P) (ha : a ≠ 0) (ht : Top H.split i a P x m) :
    F.normalPair (ray i a m) (ray i a m) = F.normalPair i i :=
  H.norm (H.split.weight_proj _ _) ht.nonzero (ht.limit _ H.regular h ha H.weight)

theorem fixed_at (h : Scaled F a P) (ha : a ≠ 0)
    (hy : y ∈ d.weights.eig π j) (hn : y ≠ 0) (hl : OrbitLimit π x y)
    (hp : 0 ≤ F.normalPair j a) (t : K) : π (specializeAt t P) y = y := by
  obtain ⟨g,_,c,_,_,he⟩ := H.fixed _ _ hy hn hl
  obtain ⟨n,ht⟩ := h.exists_top H.split H.regular ha hy hn
  rcases n.eq_zero_or_pos with rfl|hh
  · exact ht.constant _ H.regular h ha hy _
  have hu := OrbitLimit.trans (show InOrbit π x y from ⟨g,c,he⟩)
    (ht.limit _ H.regular h ha hy)
  have he' := (H.norm (H.split.weight_proj _ _) ht.nonzero hu).trans (H.norm hy hn hl).symm
  exact (hp.not_gt (F.ray_sign ha hh he').1).elim

theorem fixed_path (h : Scaled F a P) (ha : a ≠ 0) (hp : 0 ≤ F.normalPair i a) (t : K) :
    π (specializeAt t P) x = x := by
  obtain ⟨n,ht⟩ := h.exists_top H.split H.regular ha H.weight H.nonzero
  rcases n.eq_zero_or_pos with rfl|hh
  · exact ht.constant _ H.regular h ha H.weight _
  exact (hp.not_gt (F.ray_sign ha hh (H.top_norm h ha ht)).1).elim

theorem top_fixed (h : Scaled F a P) (ha : a ≠ 0) (ht : Top H.split i a P x m)
    (hm : 0 < m) (t : K) :
    π (specializeAt t P) (component H.split i a P x m) = component H.split i a P x m :=
  H.fixed_at h ha (H.split.weight_proj _ _) ht.nonzero (ht.limit _ H.regular h ha H.weight)
    (F.ray_sign ha hm (H.top_norm h ha ht)).2.le t

end ExtremeOrbit
end Data
end
end CharTwo.AffineGroup.Flag
