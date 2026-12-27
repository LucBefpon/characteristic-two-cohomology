import CharTwo.OrbitDensity

/-!
# Saturation from the top rows

If an equivariant subalgebra of the right stabilizer invariants fills
the indicated rows, then it equals the whole algebra. Subtract a lift
of the top row and descend by one height. No finiteness or normality
of the invariant ring is required.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace Flag.Data
variable [Infinite K] {J : Subgroup (G.Point K)} {X : G.AlgebraAction B} {f : B →ₐ[K] A}

theorem regular_matrix_map
    (act : ∀ g x, f (X.act g x) = G.regularL g (f x)) (i : F.P) (x : B) :
    d.regular_split.matrix G.ε.toLinearMap i (f x) = d.matrix X (G.ε.comp f) i x := by
  funext g
  rw [Weights.Split.matrix_apply, matrix_apply, ← act, AlgHom.comp_apply]
  have he := (d.split X.rep).natural d.regular_split f.toLinearMap
    (fun t _ y => (congrArg f (X.act_rep t y)).trans (act t y)) i (X.act g⁻¹ x)
  exact congrArg G.ε he.symm

theorem mem_W_iff_regular (inj : Function.Injective f)
    (act : ∀ g x, f (X.act g x) = G.regularL g (f x)) {m : ℤ} {x : B} :
    x ∈ d.W X.rep m ↔ f x ∈ d.regular_split.level m := by
  have he : ∀ g x, f.toLinearMap (Representation.onPoints X.rep g x) = G.regularL g (f.toLinearMap x) :=
    fun g y => (congrArg f (X.act_rep g y)).trans (act g y)
  refine ⟨(d.split X.rep).level_map d.regular_split f.toLinearMap he,fun hx g i hi => ?_⟩
  apply inj
  rw [map_zero]
  exact ((d.split X.rep).natural d.regular_split f.toLinearMap (fun t _ => he t) i _).trans
    ((congrArg (d.regular_split.proj i) (he g x)).trans (hx g i hi))

namespace OrbitData
variable (h : d.OrbitData J)
include h

theorem negative {m : ℤ} (hm : m < 0) {a : A} (ha : a ∈ G.rightInvariants J)
    (hx : a ∈ d.regular_split.level m) : a = 0 := by
  let s := d.regular_split
  let Y := (G.rightInvariants J).toSubmodule ⊓ s.level m
  have hs : Weights.Stable G.regularL Y := fun g x h =>
    ⟨rightInvariants_stable J g x h.1,s.level_stable m g x h.2⟩
  by_contra hn
  have hy : Y ≠ ⊥ := fun e => hn ((Y.eq_bot_iff.mp e) a ⟨ha,hx⟩)
  obtain ⟨i,x,hx,ne,hi⟩ := s.highest (h.contracts.raises s (regular_coefficients G))
    hs (m := m) (fun _ ha => s.bound ha.2) hy
  have he := d.height_nonneg ⟨i,(h.test hx.1 ne hi).2⟩
  exact hm.not_ge (he.trans (s.height_le (s.bound hx.2) hi.1 ne))

theorem lower {m : ℤ} {a : A} (ha : a ∈ G.rightInvariants J)
    (hx : a ∈ d.regular_split.level m)
    (hz : ∀ i : d.Λ, d.height i.val = m → d.regular_split.matrix G.ε.toLinearMap i.val a = 0) :
    a ∈ d.regular_split.level (m-1) := by
  intro g i hi
  change m-1 < d.height i at hi
  by_cases hi' : m < d.height i
  · exact hx g i hi'
  have he : d.height i = m := by omega
  by_contra hn
  let s := d.regular_split
  have hhighest := s.proj_highest (h.contracts.raises s (regular_coefficients G))
    (s.level_stable _ g _ hx) (i := i) he
  have hm := s.proj_mem (fun t _ => rightInvariants_stable J t) (rightInvariants_stable J g a ha) i
  obtain ⟨hne,hmem⟩ := h.test hm hn hhighest
  have hzero := congrFun (hz ⟨i,hmem⟩ he) g⁻¹
  rw [Weights.Split.matrix_apply, inv_inv] at hzero
  exact hne hzero

theorem saturated (p : d.Peaks X (G.ε.comp f)) (full : p.Full)
    (inv : ∀ x, f x ∈ G.rightInvariants J)
    (act : ∀ g x, f (X.act g x) = G.regularL g (f x)) :
    f.range = G.rightInvariants J := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact inv x
  suffices step : ∀ n : ℕ, ∀ m : ℤ, m < n → ∀ a ∈ G.rightInvariants J,
      a ∈ d.regular_split.level m → a ∈ f.range by
    intro a ha
    obtain ⟨n,hn⟩ := regularL_exhaust d.regular_split a
    exact step ((heightCut n).toNat+1) _ (by omega) a ha hn
  intro n
  induction n with
  | zero =>
    intro m hm a ha hx
    rw [h.negative (by omega : m < 0) ha hx]
    exact f.range.zero_mem
  | succ n ih =>
    intro m hm a ha hx
    let v : p.Row m := fun i => ⟨d.regular_split.matrix G.ε.toLinearMap i.val.val a,
      matrix_induced (h.contracts.lowers d.regular_split (regular_coefficients G)) _ (by
        change a ∈ d.regular_split.level (d.height i.val.val)
        rw [p.expansion.mem_row.mp i.property]
        exact hx)⟩
    obtain ⟨x,hxv⟩ := full m v
    have hfx : f x.val ∈ d.regular_split.level m :=
      (d.split X.rep).level_map d.regular_split f.toLinearMap
        (fun g y => (congrArg f (X.act_rep g y)).trans (act g y)) x.property
    have hz := (G.rightInvariants J).sub_mem ha (inv x.val)
    have hy : a - f x.val ∈ d.regular_split.level (m-1) := by
      apply h.lower hz ((d.regular_split.level m).sub_mem hx hfx)
      intro i hi
      rw [map_sub, sub_eq_zero, regular_matrix_map act]
      exact (congrArg Subtype.val (congrFun hxv ⟨i,p.expansion.mem_row.mpr hi⟩)).symm
    have hs := ih (m-1) (by omega) _ hz hy
    exact (sub_add_cancel a (f x.val)) ▸ f.range.add_mem hs (AlgHom.mem_range_self f x.val)

end OrbitData
end Flag.Data

namespace AlgebraAction
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  {X : G.AlgebraAction B} {y : B →ₐ[K] K} {f : C →ₐ[K] X.firstInvariants}
  (s : G.Smooth) (Y : G.AlgebraAction C) (hf : Representation.FactorsFrobenius Y.rep)
  (eq : Y.Equivariant X (X.firstInvariants.val.comp f))
  (h : d.OrbitData (X.stabilizer y)) (inj : Function.Injective (X.pullOrbit y f))

include h eq inj in
theorem orbit_peaks :
    d.Peaks (Y.untwist s hf) (G.ε.comp (X.orbitRoot y f s)) :=
  h.peaks _ _ (X.orbitRoot_injective y f s inj) (X.orbitRoot_invariant y f s)
    (X.orbitRoot_act y f s Y hf eq)

include h eq inj in
/-- The same lower bound gives both the orbit equality and the three
assertions about the untwisted representation in Theorem B. -/
theorem orbit_conclusions (fin : d.FiniteSections) (sec : d.HasSections)
    (lo : ∀ m : ℤ, h.expansion.size m ≤ Module.finrank K (d.W (Y.untwist s hf).rep m)) :
    X.OrbitBounds y f ∧ d.WeightConclusion (Y.untwist s hf) := by
  have p := orbit_peaks s Y hf eq h inj
  have full := p.full_of_lower fin lo
  have he := h.saturated p full (X.orbitRoot_invariant y f s) (X.orbitRoot_act y f s Y hf eq)
  refine ⟨⟨inj,fun a ha => ?_⟩,p.conclusion sec full⟩
  rw [← he] at ha
  obtain ⟨x,rfl⟩ := ha
  exact ⟨Untwist.val x,(X.orbitRoot_sq y f s x).symm⟩

end AlgebraAction
end
end CharTwo.AffineGroup
