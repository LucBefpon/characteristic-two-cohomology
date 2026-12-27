import RealizationDerived
import CharTwo.LocalTorusNormal

/-! # Solvability excludes the negative weights in an overgroup of the rising subgroup -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Operators
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice MatrixHull
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {L M : Type} [Field L] [CharZero L]
  [AddCommGroup M] [Module L M] [Module.Finite L M] (S : Operators d L M)
  {X : Module.End L M} {a : F.P}
  {J : Subgroup (S.algebraic.Point L)}

omit [CharZero L] [Module.Finite L M] in
theorem undo_conj (u : (Module.End L M)ˣ) {V : Submodule L (Module.End L M)}
    {Y : Module.End L M} (hn : X ≠ 0) (hx : X ∈ V) (hh : ∃ c : L, c • Y = conj u X) :
    conj u⁻¹ Y ∈ V := by
  obtain ⟨c,hc⟩ := hh
  have he := congrArg (conj u⁻¹) hc
  rw [map_smul,← conj_mul,inv_mul_cancel,conj_one] at he
  exact undo_scale (show c ≠ 0 by intro h;rw [h,zero_smul] at he;exact hn he.symm)
    (he.symm ▸ hx)

theorem excludes_triple (hJ : Group.IsSolvable J) (u : (Module.End L M)ˣ) (i : Node d)
    (hp : conj u (S.rise i) ∈ directions J) (hn : conj u (S.fall i) ∈ directions J) : False := by
  have h1 : br (conj u (S.rise i)) (conj u (S.fall i)) = conj u (S.H (d.coroot i.val)) := by
    rw [← conj_br,S.cross_self]
  have h2 : br (conj u (S.H (d.coroot i.val))) (conj u (S.rise i)) =
      (2 : L) • conj u (S.rise i) := by
    rw [← conj_br,(S.rise_shift i).toral,(d.reflection _ (nodeRoot i)).1,Int.cast_ofNat,map_smul]
  have h3 : br (conj u (S.H (d.coroot i.val))) (conj u (S.fall i)) =
      (-(2 : L)) • conj u (S.fall i) := by
    rw [← conj_br,(S.fall_shift i).toral,neg_pair,(d.reflection _ (nodeRoot i)).1,Int.cast_neg,
      Int.cast_ofNat,map_smul]
  exact conj_ne u (S.cross_ne i) (perfect_obstruction hJ hp hn h1 two_ne_zero
    (neg_ne_zero.mpr two_ne_zero) h2 h3)

variable [Infinite K]

theorem excludes_pair (hs : d.RootSupport) (hd : d.NoDouble) (hJ : Group.IsSolvable J)
    (ha : a ∈ d.roots) {v w : S.algebraic.lie}
    (hv : v ∈ subgroupLie J) (hw : w ∈ subgroupLie J) (hp : v ≠ 0) (hn : w ≠ 0)
    (hp' : S.T.Weight a v) (hn' : S.T.Weight (-a) w) : False := by
  have h0 := ((d.positive _).mp ha).1
  have pv := S.weight_iff.mp hp'
  have pw := S.weight_iff.mp hn'
  obtain ⟨i,u,hu,huv,huw⟩ := S.toSimple hs hd ha
  have hnv : tangent S.group v ≠ 0 :=
    fun e => hp (tangent_injective S.group (e.trans (map_zero _).symm))
  have hnw : tangent S.group w ≠ 0 :=
    fun e => hn (tangent_injective S.group (e.trans (map_zero _).symm))
  apply S.excludes_triple hJ u⁻¹ i
  · exact undo_conj u hnv ⟨v,hv,rfl⟩
      (S.simple_line hs hd i (S.stable hu (S.tangent_mem h0 pv)) (huv _ pv))
  exact undo_conj u hnw ⟨w,hw,rfl⟩
    (S.negative_line hs hd i (S.stable hu (S.tangent_mem (neg_ne_zero.mpr h0) pw)) (huw _ pw))

theorem overgroup_positive (hs : d.RootSupport) (hd : d.NoDouble) (hJ : Group.IsSolvable J)
    (hle : S.T.rising d.twiceRho ≤ J) {v : S.algebraic.lie}
    (hv : v ∈ subgroupLie J) (hn : v ≠ 0) (ha : a ≠ 0) (hw : S.T.Weight a v) : a ∈ d.roots := by
  rcases S.support hs hd hn ha hw with he|he
  · exact he
  obtain ⟨w,hwh,hwn,hww⟩ := S.realize_root hs hd he
  exact (S.excludes_pair hs hd hJ he (Hull.lie_le hle hwh) hv hwn hn hww
    (by rw [neg_neg];exact hw)).elim

#print axioms excludes_pair
#print axioms overgroup_positive
end PhaseTwo.Manuscript.Forms.Construction.Operators
