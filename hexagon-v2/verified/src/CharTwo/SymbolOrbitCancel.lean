import CharTwo.SymbolOrbitReciprocal

/-!
# Canceling paths of equal torus weight modulo the Borel

All paths moving the flag have the same top order by the invariant
form. A reciprocal polynomial with nonzero endpoints permits
cancellation of that component. The resulting path must fix the
initial flag and therefore belongs to its stabilizer.
-/
namespace CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
open Point CharTwo.Lattice Symbol Polynomial Path Path.Scaled
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup V] [Module K V] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {π : Action K (G.Point K) V} {i a : F.P}
    {x : V} (H : d.ExtremeOrbit π i x) (red : G.Reductive) (hc : F.T.SelfCentralizing)
    {P Q : G.Point K[X]}

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem moves (ha : a ≠ 0) (h : Scaled F a P) (hp : ¬ ∀ t, specializeAt t P ∈ F.plus) :
    ∃ m, 0 < m ∧ Top H.split i a P x m := by
  obtain ⟨m,ht⟩ := h.exists_top H.split H.regular ha H.weight H.nonzero
  rcases m.eq_zero_or_pos with rfl|hm
  · exact (hp (H.stabilizer P h.center (ht.constant _ H.regular h ha H.weight))).elim
  exact ⟨_,hm,ht⟩

include H red hc

theorem cancel (ha : a ≠ 0) (h : Scaled F a P) (k : Scaled F a Q)
    (hp : ¬ ∀ t, specializeAt t P ∈ F.plus) (hq : ¬ ∀ t, specializeAt t Q ∈ F.plus) :
    ∃ c : K, c ≠ 0 ∧ ∀ t, specializeAt t (Path.scale P c * Q) ∈ F.plus := by
  obtain ⟨m,hm,ht⟩ := H.moves ha h hp
  have he {R : G.Point K[X]} (u : Scaled F a R) (hu : ¬ ∀ t, specializeAt t R ∈ F.plus) :
      Top H.split i a R x m := by
    obtain ⟨n,hn,hv⟩ := H.moves ha u hu
    rwa [F.ray_unique ha hn hm (H.top_norm u ha hv) (H.top_norm h ha ht)] at hv
  obtain ⟨e,hd⟩ := H.detector red hc (H.split.weight_proj _ _) ht.nonzero
    (ht.limit _ H.regular h ha H.weight)
  have hd' {R : G.Point K[X]} (u : Scaled F a R) (hu : ¬ ∀ t, specializeAt t R ∈ F.plus) :
      e (component H.split i a R x m) ≠ 0 :=
    hd _ (H.split.weight_proj _ _) (he u hu).nonzero
      ((he u hu).limit _ H.regular u ha H.weight)
  obtain ⟨c,hc',hz⟩ := cancel_component H.split H.regular h k ha H.weight hm e (hd' h hp) (hd' k hq)
  exact ⟨c,hc',by_contra fun hh => hd' ((h.scale _).mul k) hh hz⟩

end
end CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
