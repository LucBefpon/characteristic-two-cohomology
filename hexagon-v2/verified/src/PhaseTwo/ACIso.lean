import PhaseTwo.ACPropagation

/-!
# Regularity of the exponential and its inverse when the defect vanishes

A toral functional vanishing on the selected Weyl orbits vanishes on the
central characters. It then vanishes on all lifted fundamental weights by
propagation, and therefore on the entire character lattice.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


def Kills (d : F.Data) (χ : F.P →+ K) (x : F.P) : Prop :=
  ∀ w ∈ d.reflections, χ (w x) = 0

def Vanishing (d : F.Data) (χ : F.P →+ K) : Prop :=
  ∀ (lam : F.P) (r : ℕ), Natural d lam r → Kills d χ lam

variable {χ : F.P →+ K}

section
omit [Algebra.FiniteType K A]

omit [CharP K 2] [IsAlgClosed K] in
theorem Kills.value (h : Kills d χ a) : χ a = 0 := h _ d.reflections.one_mem

omit [CharP K 2] [IsAlgClosed K] in
theorem Kills.reflect (h : Kills d χ a) (i : Node d)
    (hp : (Lattice.pair a (d.coroot i.val) : K) ≠ 0) : Kills d χ i.val := by
  intro w hw
  have h' := h _ (d.reflections.mul_mem hw (d.reflection_mem i.val (node_root i)))
  rw [mul_apply_eq_comp,reflection_apply,map_sub,map_smul,map_sub,map_zsmul,
    h _ hw,zero_sub,neg_eq_zero,zsmul_eq_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left hp

omit [IsAlgClosed K] in
theorem odd_one (r : ℕ) : (↑(↑(2*r+1 : ℕ) : ℤ) : K) = 1 := by
  have ht : (2 : K) = 0 := CharP.cast_eq_zero K 2
  push_cast
  rw [ht,zero_mul,zero_add]

omit [CharP K 2] in
theorem Vanishing.central (h : Vanishing d χ) (hs : d.RootSupport) (hd : d.NoDouble)
    (hx : ∀ i : Node d, Lattice.pair a (d.coroot i.val) = 0) : χ a = 0 := by
  have he (b : F.P) (hb : b ∈ d.roots) : Lattice.pair a (d.coroot b) = 0 := by
    obtain ⟨_,v,_,hv,_⟩ := root_coords hs hd hb
    rw [← hv,pair_coSum]
    exact Finset.sum_eq_zero fun i _ => by rw [hx,mul_zero]
  apply (h a 0 ?_).value
  refine ⟨fun b hb => (he b hb).ge,fun b hb => Or.inl (hx ⟨b,hb⟩),?_⟩
  rw [degree_sum,Finset.sum_eq_zero (fun b hb => he b (d.recursion.subset hb))]
  norm_num

theorem Vanishing.expansion (h : Vanishing d χ) (hs : d.RootSupport) (hd : d.NoDouble)
    (μ : OddWeights d) (x : F.P) :
    χ x = ∑ i : Node d, Lattice.pair x (d.coroot i.val) • χ (μ.weight i) := by
  let u : Node d → ℤ := fun i => Lattice.pair x (d.coroot i.val)
  have he := h.central hs hd
    (a := (↑(2*μ.r+1 : ℕ) : ℤ) • x - ∑ i, u i • μ.weight i) (by
      intro i
      rw [sub_pair,smul_pair,μ.pair_sum,mul_comm,sub_self])
  rw [map_sub,map_zsmul,map_sum,zsmul_eq_mul,odd_one,one_mul,sub_eq_zero] at he
  simp only [map_zsmul] at he
  exact he

theorem Vanishing.advance (h : Vanishing d χ) (hs : d.RootSupport) (hd : d.NoDouble)
    (μ : OddWeights d) (i j : Node d)
    (hi : Kills d χ i.val ∧ χ (μ.weight i) = 0)
    (he : off d i j = 1) (hk : ∀ k, k ≠ j → 0 < off d i k →
      Kills d χ k.val ∧ χ (μ.weight k) = 0) :
    Kills d χ j.val ∧ χ (μ.weight j) = 0 := by
  have hne : i ≠ j := by
    rintro rfl
    rw [off_diag] at he
    omega
  have hc : Lattice.pair i.val (d.coroot j.val) = -1 := by
    change cartan d i j = -1
    rw [off_entry,ite_eq_right hne,he,zero_sub]
  refine ⟨hi.1.reflect j (by rw [hc,Int.cast_neg,Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero),?_⟩
  have hx := h.expansion hs hd μ i.val
  rw [hi.1.value,Finset.sum_eq_single j] at hx
  · rw [hc,neg_one_smul,eq_neg_iff_add_eq_zero,zero_add] at hx
    exact hx
  · intro k _ hkj
    by_cases hik : i = k
    · subst k
      rw [hi.2,smul_zero]
    rcases (off_nonneg hs i k).eq_or_lt with hz|hp
    · have hz' : Lattice.pair i.val (d.coroot k.val) = 0 := by
        change cartan d i k = 0
        rw [off_entry,ite_eq_right hik,← hz,sub_zero]
      rw [hz',zero_smul]
    rw [(hk k hkj hp).2,smul_zero]
  · exact fun hh => (hh (Finset.mem_univ j)).elim

theorem toralTest (hs : d.RootSupport) (hd : d.NoDouble) (hex : d.Expansion)
    (w : d.Representative) (ha : AntiFixedCocharEqCascadeSpan d)
    (μ : OddWeights d) : ToralTest d := by
  intro χ hχ x
  change Vanishing d χ at hχ
  let P := fun i : Node d => Kills d χ i.val ∧ χ (μ.weight i) = 0
  have hp (c : Crown d) (i : Node d) (hi : 0 < c.out i) : P i := by
    have hh := hχ _ _ (c.natural hs hd hex w ha hi μ)
    refine ⟨hh.reflect i ?_,hh.value⟩
    rw [μ.pair,ite_eq_left rfl,odd_one]
    exact one_ne_zero
  rw [hχ.expansion hs hd μ]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨c,hi⟩ := crown_cover hs hd i
  have hh := c.induction hs hex w ha P (hp c) (hχ.advance hs hd μ) i hi
  rw [hh.2.2,smul_zero]

end

/-- Theorem D, vanishing defect implies a variety isomorphism. -/
theorem iso_of_independent (red : G.Reductive) (hi : CascadeCorootsMod2Indep red) :
    ExpIsVarietyIso red := by
  let := red.domain
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hs := rank.spaces hd
  have hex := hs.lattice rank.central
  let w := hs.longestRepresentative rank.central
  have ha := (cascadeCorootsMod2Indep_iff_antiFixedCocharEqCascadeSpan hex w.involutive).mp (hi F d)
  obtain ⟨μ⟩ := oddWeights_iff_saturated.mpr (saturated hs.support hd hex w ha)
  exact iso_of_toral_test red hi (toralTest hs.support hd hex w ha μ) (μ.oddCoroots hs.support hd)

end
end CharTwo.PhaseTwo.AC
