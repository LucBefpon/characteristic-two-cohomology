import LeviCheck.PositionGeneration

/-!
# A torus with one simple root on the wall

The half subgroup is the torus times the subgroup contracted by the chosen
cocharacter. Even for a singular dominant cocharacter it lies in the original
Borel. The proof detects the strict sign on nonzero tangent weights by
vanishing of regular functions, then uses connected subgroup generation.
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

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem half_weight_pos {r : ℕ} (T : G.Torus r) {μ i : CharTwo.Lattice r}
    (hi : i ≠ 0) {v : G.lie} (hv : v ∈ subgroupLie (T.half μ))
    (hv0 : v ≠ 0) (hw : T.Weight i v) : 0 < Lattice.pair i μ := by
  by_contra! hn
  apply hv0
  apply Subtype.ext
  apply Dual.ext
  intro b
  let sp := T.diagonal_split
  rw [← sp.sum_proj b, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hneg : j = -i
  · subst j
    exact hv _ (T.half_vanishing (neg_ne_zero.mpr hi) (sp.weight_proj (-i) b)
      (by rw [neg_pair]; omega))
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) (sub_ne_zero.mpr (Ne.symm hneg))
  have h1 := congrArg (fun w : G.lie => w.val.lin (sp.proj j b)) (hw t)
  have h2 : (localAd (T.τ t) v).val.lin (sp.proj j b) =
      (character (-j) t : K) * v.val.lin (sp.proj j b) := by
    change v.val.lin ((conjugate (T.τ t)⁻¹).pull (sp.proj j b)) = _
    have h3 := T.test_eig_iff.mp (sp.weight_proj j b) t⁻¹
    rw [G.diagonal_apply, map_inv, character_inv] at h3
    rw [h3, map_smul, smul_eq_mul, character_neg]
  rw [h2] at h1
  change _ = (character i t : K) * v.val.lin (sp.proj j b) at h1
  by_contra hnz
  have he : character (-j) t = character i t := Units.ext (mul_right_cancel₀ hnz h1)
  apply ht
  rw [sub_eq_add_neg, character_add, character_neg, ← he, character_neg,
    inv_inv, mul_inv_cancel, character_zero]

theorem half_le_plus (red : G.Reductive) (d : F.Data) {μ : F.Y}
    (hμ : ∀ a ∈ d.roots, 0 ≤ Lattice.pair a μ) : F.T.half μ ≤ F.plus := by
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let := red.domain
  let p := rank.rootGroups hd
  have hs : p.RootSpaces := rank.spaces hd
  apply F.T.generate (F.T.half_connected μ)
    (le_inf (F.T.torus_half _) F.torus_plus) rank.central
  intro i hi v hv hv0 hw
  have hpos := half_weight_pos F.T hi hv hv0 hw
  have ha : i ∈ d.roots := by
    rcases rank.support i hi v hv0 hw with h|h
    · exact h
    have := hμ _ h
    rw [neg_pair] at this
    omega
  obtain ⟨c,rfl⟩ := hs.plus i ha v hw
  exact (p.root i ha).plus.velocity (B := F.T.half μ ⊓ F.plus)
    (fun t => ⟨F.T.rising_half _ ((p.root i ha).plus.contracted _ hpos t).rising,
      ((p.root i ha).positive t).1⟩) c

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- The sum of the two adjacent regular cocharacters divided by two. -/
def wall (d : F.Data) (a : F.P) : F.Y := d.twiceRho + -(d.coroot a)

theorem wall_zero (red : G.Reductive) {a : F.P} (ha : a ∈ simpleRoots d.roots) :
    Lattice.pair a (wall d a) = 0 := by
  rw [wall, pair_add, Torus.reverse_pair, (d.reflection a (mem_simpleRoots.mp ha).1).1,
    ← height, d.simple_height red ha, add_neg_cancel]

theorem wall_pos (red : G.Reductive) {a b : F.P} (ha : a ∈ simpleRoots d.roots)
    (hb : b ∈ d.roots) (hne : b ≠ a) : 0 < Lattice.pair b (wall d a) := by
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have h₀ := d.simple_height red ha
  have h₁ := rank.support.positive b hb
  unfold height at h₀ h₁
  have h₂ := rank.support.positive _ (rank.support.simple_reflects hd ha hb hne.symm)
  rw [reflection_apply, height, sub_pair, smul_pair, h₀] at h₂
  rw [wall, pair_add, Torus.reverse_pair]
  omega

theorem wall_half (red : G.Reductive) {a : F.P} (ha : a ∈ simpleRoots d.roots) :
    F.T.half (wall d a) ≤ F.plus := by
  apply half_le_plus red d
  intro b hb
  by_cases he : b = a
  · rw [he, wall_zero red ha]
  exact (wall_pos red ha hb he).le

end PhaseTwo.Rep
