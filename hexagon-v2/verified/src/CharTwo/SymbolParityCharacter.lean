import CharTwo.SymbolParityDual

/-! # Height parity for every occurring torus weight of either cohomology algebra -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
variable {M : Type} [AddCommGroup M] [Module K M]
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data) (red : G.Reductive)

theorem weight_mod_degree (V : G.Representation M) (P : Submodule K M)
    [Module.Finite K P] (q : ℕ)
    (hf : ∃ L : Finset d.Λ, (∀ i, i ∈ L ↔ d.degree i.val = q) ∧
      ∀ a : F.P, Module.finrank K (P ⊓ d.schemeWeight V a : Submodule K M) =
        ∑ i ∈ L, Module.finrank K (d.schemeWeight
          (Induced.rep (G.separating_of_smooth red.smooth) d.weights i.val) a))
    {a : F.P} {m : M} (hm : m ∈ P) (hn : m ≠ 0) (hw : m ∈ d.schemeWeight V a) :
    d.height a ≡ q [ZMOD 2] := by
  obtain ⟨L,hL,hf⟩ := hf
  by_contra hne
  have h₀ : Module.finrank K (P ⊓ d.schemeWeight V a : Submodule K M) = 0 := by
    rw [hf a]
    apply Finset.sum_eq_zero
    intro i hi
    let := d.nabla_any_finite red i.val
    apply Submodule.finrank_eq_zero.mpr
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    by_contra hny
    have hpa := d.induced_weight_parity red i.val a hny hy
    have hpi := d.degree_mod_height red i.property.1
    rw [← (hL i).mp hi] at hne
    exact hne (hpa.trans hpi.symm)
  let := Submodule.finiteDimensional_of_le
    (show P ⊓ d.schemeWeight V a ≤ P from inf_le_left)
  exact hn ((Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp h₀) m ⟨hm,hw⟩)

theorem cup_weight_parity {q : ℕ} {a : F.P} {m : Untwist K G.H}
    (hm : m ∈ Untwist.sub (G.Hq q)) (hn : m ≠ 0)
    (hw : m ∈ d.schemeWeight (G.cupUntwist red.smooth).rep a) :
    d.height a ≡ q [ZMOD 2] := by
  let := (CharTwo.theoremB K G red F d).character.finite_degree q
  exact d.weight_mod_degree red _ _ q (d.scheme_character red q) hm hn hw

theorem ext_weight_parity {q : ℕ} {a : F.P} {m : Untwist K G.FirstExt}
    (hm : m ∈ Untwist.sub (G.FirstExtq q)) (hn : m ≠ 0)
    (hw : m ∈ d.schemeWeight (G.extUntwist red.smooth).rep a) :
    d.height a ≡ q [ZMOD 2] := by
  let := (d.ext_character red).finite_degree q
  exact d.weight_mod_degree red _ _ q ((d.ext_character red).formula q) hm hn hw

end CharTwo.AffineGroup.Flag.Data
