import CharTwo.SymbolRootLines
import CharTwo.LocalSeparation

/-!
# Separating a single pair of opposite roots

Project each other root onto the rational hyperplane fixed by the
chosen reflection, clearing denominators. The coroot pairings and
absence of double roots imply that none of these projections vanishes.
Integral hyperplane avoidance gives the required cocharacter.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a b : F.P}

theorem PositiveHeights.same_line (hp : d.PositiveHeights) (hr : d.NoDouble)
    (ha : a ∈ d.roots) (hb : b ∈ d.roots) {k : ℤ} (he : (2 : ℤ) • b = k • a) : b = a := by
  have he' := congrArg (fun x => Lattice.pair x d.twiceRho) he
  rw [smul_pair,smul_pair] at he'
  have h₀ : 0 < k := by
    by_contra! hn
    have hh : 0 < k * Lattice.pair a d.twiceRho :=
      he' ▸ mul_pos (show (0 : ℤ) < 2 by decide) (hp _ hb)
    exact (mul_nonpos_of_nonpos_of_nonneg hn (hp _ ha).le).not_gt hh
  have hu := congrArg (fun x => Lattice.pair x (d.coroot b)) he
  rw [smul_pair,smul_pair,(d.reflection b hb).1] at hu
  have hk : k ≤ 4 := Int.le_of_dvd (by decide) ⟨_,hu⟩
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl|rfl|rfl|rfl
  · rw [one_smul,show (2:ℤ) = 1+1 from rfl,add_smul,one_smul] at he
    exact (hr b hb (he.symm ▸ ha)).elim
  · exact smul_right_injective _ (by decide : (2:ℤ) ≠ 0) he
  · omega
  · have hh : b = a+a := by
      apply smul_right_injective _ (by decide : (2:ℤ) ≠ 0)
      change (2:ℤ) • b = (2:ℤ) • (a+a)
      rw [he,smul_add,← add_smul]
      rfl
    exact (hr a ha (hh ▸ hb)).elim

structure Isolates (d : F.Data) (a : F.P) (η : F.Y) : Prop where
  root : Lattice.pair a η = 0
  other : ∀ b ∈ d.roots, b ≠ a → Lattice.pair b η ≠ 0

theorem PositiveHeights.isolate (hp : d.PositiveHeights) (hr : d.NoDouble) (ha : a ∈ d.roots) :
    ∃ η : F.Y, d.Isolates a η := by
  let proj (b : F.P) := (2:ℤ) • b - Lattice.pair b (d.coroot a) • a
  let S := (d.roots.erase a).image proj
  have hn : ∀ b ∈ S, b ≠ 0 := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hne,hc⟩ := Finset.mem_erase.mp hc
    exact sub_ne_zero.mpr (fun he => hne (hp.same_line hr ha hc he))
  obtain ⟨x,hx⟩ := avoid S hn
  let η := (2:ℤ) • x + (-Lattice.pair a x) • d.coroot a
  have he (b : F.P) : Lattice.pair b η = Lattice.pair (proj b) x := by
    rw [show η = _ from rfl,pair_add,local_pair_scale,local_pair_scale,
      show proj b = _ from rfl,sub_pair,smul_pair,smul_pair]
    ring
  refine ⟨η,⟨?_,fun b hb hn => ?_⟩⟩
  · rw [he]
    unfold proj
    rw [(d.reflection a ha).1,sub_self,zero_pair]
  · rw [he]
    exact hx _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hn,hb⟩))

end
end CharTwo.AffineGroup.Flag.Data
