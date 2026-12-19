import CharTwo.MinorChamber
import CharTwo.MinorSaturation

/-!
# Reduction of nonvanishing to principal adjoint minors

The minimum of the ratios of two systems of positive coroot labels
removes a nonzero multiple of a determinant weight and passes to a
proper face. Descent takes care of the index of the character lattice.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

section
variable [Infinite K] (s : d.Signed) (o : d.Opposes) (w : d.Representative)
include s o w

theorem Signed.reduce (i : d.Λ) (hn : (d.radicalRoots i.val).Nonempty) :
    ∃ (j : d.Λ) (m n : ℕ), 0 < m ∧ m • i.val = j.val + n • d.determinantWeight i.val ∧
      d.radicalRoots j.val ⊂ d.radicalRoots i.val := by
  let b (a : F.P) := Lattice.pair i.val (d.coroot a)
  let c (a : F.P) := Lattice.pair (d.determinantWeight i.val) (d.coroot a)
  obtain ⟨a,ha,hmin⟩ := (d.radicalRoots i.val).exists_min_image (fun a => (b a : ℚ) / c a) hn
  have hc : 0 < c a := s.determinant_pos i.property.2 ha
  have hb : 0 < b a := (d.mem_radicalRoots.mp ha).2
  let j := c a • i.val - b a • d.determinantWeight i.val
  have hj (t : F.P) : Lattice.pair j (d.coroot t) = c a * b t - b a * c t := by
    rw [show j = _ from rfl,sub_pair,smul_pair,smul_pair]
  have hz (t : F.P) (ht : t ∈ d.roots) (ht' : t ∉ d.radicalRoots i.val) :
      Lattice.pair j (d.coroot t) = 0 := by
    have hh : b t = 0 := le_antisymm (le_of_not_gt fun hp =>
      ht' (d.mem_radicalRoots.mpr ⟨ht,hp⟩)) (i.property.2 _ ht)
    have hc' : c t = 0 := s.determinant_zero i.property.2 ht ht'
    rw [hj,hh,hc',mul_zero,mul_zero,sub_zero]
  have hd : d.Dominant j := by
    intro t ht
    by_cases ht' : t ∈ d.radicalRoots i.val
    · have hc' : 0 < c t := s.determinant_pos i.property.2 ht'
      have he := (div_le_div_iff₀ (by exact_mod_cast hc : 0 < (c a : ℚ))
        (by exact_mod_cast hc' : 0 < (c t : ℚ))).mp (hmin t ht')
      rw [hj,sub_nonneg,mul_comm (c a)]
      exact_mod_cast he
    rw [hz t ht ht']
  have hg : j ∈ d.Γ := d.Γ.sub_mem (d.Γ.smul_mem _ i.property.1)
    (d.Γ.smul_mem _ (o.determinant w i.property.1))
  refine ⟨⟨j,hg,hd⟩,(c a).toNat,(b a).toNat,by omega,?_,?_⟩
  · change (c a).toNat • i.val = j + (b a).toNat • _
    rw [← natCast_zsmul,← natCast_zsmul,Int.toNat_of_nonneg hc.le,Int.toNat_of_nonneg hb.le]
    exact (sub_add_cancel _ _).symm
  · have hsub : d.radicalRoots j ⊆ d.radicalRoots i.val := by
      intro t ht
      obtain ⟨ht,hp⟩ := d.mem_radicalRoots.mp ht
      exact by_contra fun ht' => hp.ne' (hz _ ht ht')
    refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨a,ha,fun hm => ?_⟩
    have he := (d.mem_radicalRoots.mp hm).2
    rw [hj,mul_comm,sub_self] at he
    exact lt_irrefl _ he

end

namespace RootGroups.RootSpaces
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  {p : d.RootGroups} (h : p.RootSpaces) (hc : F.T.SelfCentralizing) (red : G.Reductive)
  (minors : ∀ i : d.Λ, F.Realized (d.determinantWeight i.val))
include h hc red minors

theorem all_realized (i : d.Λ) : F.Realized i.val := by
  let := red.domain
  let := red.normal
  suffices ∀ n : ℕ, ∀ j : d.Λ, (d.radicalRoots j.val).card < n → F.Realized j.val from
    this (_+1) i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun j hj => (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    intro j hj
    rcases (d.radicalRoots j.val).eq_empty_or_nonempty with he|hne
    · have hz : j.val = 0 := by
        refine (h.lattice hc).ext j.property.1 d.Γ.zero_mem ?_
        intro a ha
        have hr := d.recursion.subset ha
        rw [zero_pair]
        exact le_antisymm (le_of_not_gt fun ht =>
          Finset.notMem_empty _ (he ▸ d.mem_radicalRoots.mpr ⟨hr,ht⟩)) (j.property.2 _ hr)
      rw [hz]
      exact Realized.zero _
    obtain ⟨k,m,l,hm,hk,hs⟩ := h.support.signed.reduce (h.opposition hc)
      (h.longestRepresentative hc) j hne
    have lt := Finset.card_lt_card hs
    apply h.saturate hc red.smooth hm
    rw [hk]
    exact (ih k (by omega)).add ((minors j).nsmul l)

theorem sections_of_minors (i : d.Λ) : G.Induced d.weights i.val ≠ ⊥ := by
  obtain ⟨x,hx⟩ := h.all_realized hc red minors i
  have hy : G.regular x ∈ G.Induced d.weights i.val :=
    hx.induced (d := d) (G.separating_of_smooth red.smooth)
  intro he
  rw [he,Submodule.mem_bot] at hy
  have hz := congrFun hy 1
  rw [G.regular_one,hx.norm] at hz
  exact one_ne_zero hz

end RootGroups.RootSpaces
end
end CharTwo.AffineGroup.Flag.Data
