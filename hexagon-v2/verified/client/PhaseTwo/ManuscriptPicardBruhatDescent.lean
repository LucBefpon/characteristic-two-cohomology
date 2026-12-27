import PhaseTwo.ManuscriptPicardBruhatFlow

/-!
# Descent to simple negative root groups
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace Bruhat

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {η θ : F.Y} {x y n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {i : d.roots}

variable [IsAlgClosed K]

theorem descent (g : Geometry d) (ha : a ∈ d.roots) :
    ∃ b ∈ simpleRoots d.roots, 0 < Lattice.pair a (d.coroot b) := by
  by_contra! h
  have hd : d.Dominant (-a) := by
    apply (g.support.positive.dominant_simple _).mpr
    intro b hb
    rw [neg_pair,neg_nonneg]
    exact h b hb
  have ht := hd a ha
  rw [neg_pair,(d.reflection _ ha).1] at ht
  omega

theorem advance (g : Geometry d) {a b : F.P} (ha : a ∈ simpleRoots d.roots) (_hb : b ∈ d.roots)
    (hp : 0 < Lattice.pair b (d.coroot a)) :
    d.height (d.rootReflection a b) < d.height b := by
  have hh := g.support.positive _ (mem_simpleRoots.mp ha).1
  rw [d.reflection_apply,height,sub_pair,smul_pair]
  exact sub_lt_self _ (mul_pos hp hh)

theorem descend (g : Geometry d) (P : Pins d) (H : Subgroup (G.Point K))
    (hu : F.T.rising d.twiceRho ≤ H)
    (hn : ∀ a (ha : a ∈ d.roots), a ∈ simpleRoots d.roots → (P a ha).n ∈ H)
    (ha : a ∈ d.roots) (q : F.Parameter (-a)) (t : K) : q.u t ∈ H := by
  suffices ∀ m : ℕ, ∀ a ∈ d.roots, d.height a ≤ m → ∀ q : F.Parameter (-a), q.u t ∈ H by
    exact this (d.height a).toNat a ha (by omega) q
  intro m
  induction m with
  | zero =>
    intro b hb h
    have := g.support.positive _ hb
    omega
  | succ m ih =>
    intro b hb h p
    obtain ⟨a,hi,hp⟩ := descent g hb
    have ha := (mem_simpleRoots.mp hi).1
    let r := P a ha
    have hr : r.n ∈ H := hn a ha hi
    have hmove := p.moved_scaled r.n r.implements
    suffices r.n * p.u t * r.n⁻¹ ∈ H by
      exact (H.mul_mem_cancel_left hr).mp ((H.mul_mem_cancel_right (H.inv_mem hr)).mp this)
    rw [←p.moved_at]
    by_cases e : a = b
    · subst b
      rw [map_neg,d.reflection_neg a ha,neg_neg] at hmove
      exact hu (root_mem (hmove.parameter g.support g.reduced (g.positive ha)) (g.support.positive _ ha) t)
    rw [map_neg] at hmove
    have hk := g.support.simple_reflects g.reduced hi hb e
    have hl := advance g hi hb hp
    exact ih _ hk (by omega) (hmove.parameter g.support g.reduced (g.negative hk))

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
