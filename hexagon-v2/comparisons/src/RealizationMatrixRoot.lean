import RealizationMirror
import RealizationProjection

/-! # Determination of the nonzero weights of the bracket span

While reducing a positive weight, a reflection can only cross to the
negative cone at its own simple root. The two height bounds on opposite
sides of a wall give this without a basis for the root lattice.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Operators
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {L M : Type} [Field L] [AddCommGroup M] [Module L M] [Module.Finite L M]
  {a : F.P} {X : Module.End L M} (S : Operators d L M)

theorem positive_term (hs : d.RootSupport) (hx : X ∈ S.space) (hw : S.Shift a X)
    (hh : 0 < d.height a) (hn : X ≠ 0) : ∃ Y, Nest S.rise a Y ∧ Y ≠ 0 := by
  by_contra! h
  exact hn ((Submodule.mem_bot L).mp (S.positive_contribution hs.positive hx hw hh ⊥
    (fun Y hY he => (he (h Y hY)).elim)))

theorem negative_term (hs : d.RootSupport) (hx : X ∈ S.space) (hw : S.Shift a X)
    (hh : d.height a < 0) (hn : X ≠ 0) : ∃ Y, Nest S.fall (-a) Y ∧ Y ≠ 0 := by
  by_contra! h
  exact hn ((Submodule.mem_bot L).mp (S.negative_contribution hs.positive hx hw hh ⊥
    (fun Y hY he => (he (h Y hY)).elim)))

theorem simple_line (hs : d.RootSupport) (hd : d.NoDouble) (i : Node d)
    (hx : X ∈ S.space) (hw : S.Shift i.val X) : ∃ c : L, c • S.rise i = X := by
  apply Submodule.mem_span_singleton.mp
  refine S.positive_contribution hs.positive hx hw (hs.positive _ (nodeRoot i)) _ ?_
  intro Y hy hn
  have he := ((hy.bound hs hd i).2 (by rw [hs.height_simple hd i.property,
    (d.reflection _ (nodeRoot i)).1])).resolve_left hn
  rw [he.2]
  exact Submodule.mem_span_singleton_self _

theorem negative_line (hs : d.RootSupport) (hd : d.NoDouble) (i : Node d)
    (hx : X ∈ S.space) (hw : S.Shift (-i.val) X) : ∃ c : L, c • S.fall i = X := by
  apply Submodule.mem_span_singleton.mp
  have hh : d.height (-i.val) < 0 := by
    rw [height,neg_pair,neg_neg_iff_pos];exact hs.positive _ (nodeRoot i)
  refine S.negative_contribution hs.positive hx hw hh _ ?_
  intro Y hy hn
  rw [neg_neg] at hy
  have he := ((hy.bound hs hd i).2 (by rw [hs.height_simple hd i.property,
    (d.reflection _ (nodeRoot i)).1])).resolve_left hn
  rw [he.2]
  exact Submodule.mem_span_singleton_self _

variable [CharZero L]

theorem matrix_positive (hs : d.RootSupport) (hd : d.NoDouble) (hx : X ∈ S.space)
    (hw : S.Shift a X) (hh : 0 < d.height a) (hn : X ≠ 0) : a ∈ d.roots := by
  have aux (n : ℕ) (b : F.P) (Y : Module.End L M) (hy : Y ∈ S.space) (hb : S.Shift b Y)
      (hp : 0 < d.height b) (hne : Y ≠ 0) (ht : d.height b ≤ n) : b ∈ d.roots := by
    induction n generalizing b Y with
    | zero => omega
    | succ n ih =>
      have h0 : b ≠ 0 := fun hz => by rw [hz,d.height_zero] at hp;omega
      obtain ⟨Z,hZ,hneZ⟩ := S.positive_term hs hy hb hp hne
      obtain ⟨i,hi⟩ := positive_node hZ.cone h0
      rcases le_or_gt (d.height b) (Lattice.pair b (d.coroot i.val)) with h|h
      · rw [(((hZ.bound hs hd i).2 h).resolve_left hneZ).1]
        exact nodeRoot i
      obtain ⟨u,hu,he⟩ := S.mirror i
      let c := d.rootReflection i.val b
      have hc : c ≠ 0 := by
        intro e
        have hm := congrArg (d.rootReflection i.val) e
        unfold c at hm
        rw [← mul_apply_eq_comp,d.reflection_involution _ (nodeRoot i),one_apply_eq_self,map_zero] at hm
        exact h0 hm
      have hheight : d.height c = d.height b - Lattice.pair b (d.coroot i.val) * 2 := by
        unfold c
        rw [d.reflection_apply,height,sub_pair,smul_pair]
        exact congrArg (fun k => d.height b - Lattice.pair b (d.coroot i.val) * k)
          (hs.height_simple hd i.property)
      have hwc : S.Shift c (conj u Y) := he _ _ hb
      have hm := S.stable hu hy
      have hnu := conj_ne u hne
      have hcpos : 0 < d.height c := by
        rcases lt_or_gt_of_ne (S.nonzero_height hs.positive hm hwc hc hnu) with hneg|hpos
        · obtain ⟨W,hW,_⟩ := S.negative_term hs hm hwc hneg hnu
          have hv := (hW.bound hs hd i).1
          have him : Lattice.pair c (d.coroot i.val) = -Lattice.pair b (d.coroot i.val) := by
            unfold c
            rw [d.reflection_apply,sub_pair,smul_pair,(d.reflection _ (nodeRoot i)).1];omega
          rw [neg_pair,him,neg_neg,show d.height (-c) = -d.height c from neg_pair _ _] at hv
          omega
        exact hpos
      have hcroot := ih c _ hm hwc hcpos hnu (by omega)
      have hneq : i.val ≠ c := by
        intro heq
        rw [← heq,hs.height_simple hd i.property] at hheight
        have him := congrArg (d.rootReflection i.val) heq
        unfold c at him
        rw [d.reflection_neg _ (nodeRoot i),← mul_apply_eq_comp,d.reflection_involution _ (nodeRoot i),
          one_apply_eq_self] at him
        rw [← him,height,neg_pair] at hp
        have hi' := hs.positive _ (nodeRoot i)
        unfold height at hi'
        omega
      have hr := hs.simple_reflects hd i.property hcroot hneq
      unfold c at hr
      rwa [← mul_apply_eq_comp,d.reflection_involution _ (nodeRoot i),one_apply_eq_self] at hr
  exact aux (d.height a).toNat _ _ hx hw hh hn (by omega)

theorem matrix_support (hs : d.RootSupport) (hd : d.NoDouble) (hx : X ∈ S.space)
    (hw : S.Shift a X) (ha : a ≠ 0) (hn : X ≠ 0) : a ∈ d.roots ∨ -a ∈ d.roots := by
  rcases lt_or_gt_of_ne (S.nonzero_height hs.positive hx hw ha hn) with h|h
  · obtain ⟨u,hu,he⟩ := S.conjugator (cascade_mem hs hd S.implemented S.simple_implemented)
    have hc := S.matrix_positive hs hd (S.stable hu hx) (he _ _ hw)
      (by rw [hs.signed.height];omega) (conj_ne u hn)
    have hr := hs.signed.cascade_negative hc
    rw [d.cascade_involution] at hr
    exact .inr hr
  exact .inl (S.matrix_positive hs hd hx hw h hn)

#print axioms simple_line
#print axioms negative_line
#print axioms matrix_support
end PhaseTwo.Manuscript.Forms.Construction.Operators
