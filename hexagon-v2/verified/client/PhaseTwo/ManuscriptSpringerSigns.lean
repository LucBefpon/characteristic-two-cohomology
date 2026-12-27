import PhaseTwo.ManuscriptSpringerSlice

/-!
# The positive, negative and parabolic cocharacters
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

theorem pair_sub' (a b c : Lattice r) : Lattice.pair a (b-c) = Lattice.pair a b - Lattice.pair a c := by
  simp only [Lattice.pair,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem pair_neg' (a b : Lattice r) : Lattice.pair a (-b) = - Lattice.pair a b := by
  simp only [Lattice.pair,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

variable [Infinite K]

theorem min_height (g : Geometry d) (ha : a ∈ d.roots) : 2 ≤ d.height a := by
  have hp := g.support.positive
  by_cases h : ∀ b ∈ d.roots, ∀ c ∈ d.roots, b + c ≠ a
  · exact (g.support.height_simple g.reduced (mem_simpleRoots.mpr ⟨ha,h⟩)).ge
  push Not at h
  obtain ⟨b,hb,c,hc,rfl⟩ := h
  rw [d.height_add]
  have := hp _ hb
  have := hp _ hc
  omega

theorem simple_iff (g : Geometry d) (ha : a ∈ d.roots) :
    a ∈ simpleRoots d.roots ↔ d.height a = 2 := by
  refine ⟨g.support.height_simple g.reduced, fun hh => mem_simpleRoots.mpr ⟨ha,?_⟩⟩
  rintro b hb c hc rfl
  rw [d.height_add] at hh
  have := min_height g hb
  have := min_height g hc
  omega

def wallLine (d : F.Data) (a : F.P) := d.twiceRho - d.coroot a

theorem on_wall (g : Geometry d) (ha : a ∈ simpleRoots d.roots) :
    Lattice.pair a (wallLine d a) = 0 := by
  rw [wallLine,pair_sub',←height,g.support.height_simple g.reduced ha,
    (d.reflection _ (mem_simpleRoots.mp ha).1).1,sub_self]

theorem off_wall (g : Geometry d) (ha : a ∈ simpleRoots d.roots)
    {b : F.P} (hb : b ∈ d.roots) (hn : a ≠ b) : 0 < Lattice.pair b (wallLine d a) := by
  have hp := g.support.positive _ (g.support.simple_reflects g.reduced ha hb hn)
  have hq := g.support.positive b hb
  change 0 < Lattice.pair (b - Lattice.pair b (d.coroot a) • a) d.twiceRho at hp
  rw [sub_pair,smul_pair,←height,←height,g.support.height_simple g.reduced ha] at hp
  rw [wallLine,pair_sub',←height]
  omega

theorem positive_wall (g : Geometry d) (ha : a ∈ simpleRoots d.roots)
    {b : F.P} (hb : b ∈ d.signedRoots) (h : 0 < Lattice.pair b (wallLine d a)) : b ∈ d.roots := by
  rcases (d.mem_signedRoots _).mp hb with h'|h'
  · exact h'
  have hn : Lattice.pair (-b) (wallLine d a) < 0 := by rw [neg_pair];omega
  by_cases he : a = -b
  · subst a
    rw [on_wall g ha] at hn
    omega
  exact (hn.not_ge (off_wall g ha h' he).le).elim

end
end PhaseTwo.ManuscriptSpringer
