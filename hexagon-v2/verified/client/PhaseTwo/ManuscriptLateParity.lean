import PhaseTwo.ABDimensionWeights
import CharTwo.SymbolParityCorollary
import CharTwo.SymbolBiOrderHighest

/-! # Corollary 11.1, dimension of odd cohomology

The longest element pairs the weights in odd degree without fixed points.
This gives the dimension consequence directly in characteristic two.
-/

namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol PhaseTwo.ABDimension
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

private theorem longest_rank [Infinite K] {F : G.Flag} (d : F.Data)
    {M : Type} [AddCommGroup M] [Module K M] (V : G.Representation M) (U : Submodule K M)
    (st : Weights.Stable V.onPoints U) (w : d.Representative) (a : F.P) :
    Module.finrank K (slice d V U a) = Module.finrank K (slice d V U (d.w₀ a)) := by
  have act : F.Implements w.n d.w₀.toLinearMap := w.acts
  have move (i : F.P) (x : M) (hx : x ∈ slice d V U i) :
      V.onPoints w.n x ∈ slice d V U (d.w₀ i) := by
    refine ⟨st w.n x hx.1,?_⟩
    have hh : x ∈ d.weight V i := d.schemeWeight_eq V i ▸ hx.2
    rw [d.schemeWeight_eq]
    exact act.weight (d := d) hh
  have invol (x : M) : V.onPoints w.n (V.onPoints w.n x) = x := by
    have hn : w.n * w.n = 1 := by simpa only [w.inv] using inv_mul_cancel w.n
    rw [← mul_apply_eq_comp,← map_mul,hn,map_one,one_apply_eq_self]
  let e : slice d V U a ≃ₗ[K] slice d V U (d.w₀ a) :=
    { toFun := fun x => ⟨V.onPoints w.n x.val,move _ _ x.property⟩
      invFun := fun x => ⟨V.onPoints w.n x.val,by
        simpa only [w.involution a] using move _ _ x.property⟩
      left_inv := fun _ => Subtype.ext (invol _)
      right_inv := fun _ => Subtype.ext (invol _)
      map_add' := fun _ _ => Subtype.ext (map_add (V.onPoints w.n) _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul (V.onPoints w.n) _ _) }
  exact e.finrank_eq

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Every odd cohomology group has even dimension, for both models. -/
theorem odd_dimension_even (red : G.Reductive) (q : ℕ) (hq : Odd q) :
    Even (Module.finrank K (G.FirstExtq q)) ∧ Even (Module.finrank K (G.Hq q)) := by
  classical
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  let p := d.orderSectionData red
  let V := (G.extUntwist red.smooth).rep
  let U := Untwist.sub (G.FirstExtq q)
  have st : Weights.Stable V.onPoints U := Flag.Data.ext_parity_stable red q
  let fin : Module.Finite K U := (d.ext_character red).finite_degree q
  let S := (d.weight_support V U fin).toFinset
  have mem (a : F.P) : a ∈ S ↔ slice d V U a ≠ ⊥ := Set.Finite.mem_toFinset _
  have hout (a : F.P) (ha : a ∉ S) : slice d V U a = ⊥ :=
    Classical.byContradiction fun h => ha ((mem a).mpr h)
  let (a : F.P) : Module.Finite K (slice d V U a) := Module.Finite.of_injective
    (Submodule.inclusion (inf_le_left : slice d V U a ≤ U)) (Submodule.inclusion_injective _)
  have onS (a : F.P) (ha : a ∈ S) : d.w₀ a ∈ S := by
    apply (mem _).mpr
    intro h
    apply (mem _).mp ha
    apply Submodule.finrank_eq_zero.mp
    rw [longest_rank d V U st p.representative a]
    exact Submodule.finrank_eq_zero.mpr h
  have ne (a : F.P) (ha : a ∈ S) : d.w₀ a ≠ a := by
    intro e
    obtain ⟨v,hv,hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((mem _).mp ha)
    have he := d.ext_weight_parity red (q := q) (a := a) hv.1 hv₀ hv.2
    have hr := p.opposes.reverses p.representative a
    rw [e] at hr
    change d.height a % 2 = (q : ℤ) % 2 at he
    obtain ⟨k,hk⟩ := hq
    omega
  have h : Even (Module.finrank K U) := by
    rw [finrank_weights d V U st S hout,even_iff_two_dvd]
    apply (CharP.cast_eq_zero_iff K 2 _).mp
    rw [Nat.cast_sum]
    apply Finset.sum_involution (fun a _ => d.w₀ a) _ (fun a ha _ => ne a ha) onS
      (fun a _ => p.representative.involution a)
    intro a _
    rw [← longest_rank d V U st p.representative a,CharTwo.add_self_eq_zero]
  have hu : Module.finrank K U = Module.finrank K (G.FirstExtq q) := Untwist.finrank _
  let := (CharTwo.theoremB K G red F d).character.finite_degree q
  have hc : Module.finrank K U = Module.finrank K (G.Hq q) :=
    (G.untwistedDegreeEquiv q).finrank_eq.trans (Untwist.finrank _)
  exact ⟨hu ▸ h,hc ▸ h⟩

end
end PhaseTwo.ManuscriptLate
