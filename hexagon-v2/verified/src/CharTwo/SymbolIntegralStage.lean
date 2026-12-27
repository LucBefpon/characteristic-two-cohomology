import CharTwo.SymbolIntegralTransfer
import CharTwo.SymbolIntegralWeights
import CharTwo.SymbolOrdinaryRank

/-!
# Reduction of a finite rational space inside a two-sided stage

The integral torus projection and the common regular coaction preserve
the weight bound on all translates. The saturated lattice calculation
therefore provides the lower rank inequality on the actual special
fiber, from any rational subspace of the corresponding generic stage.
-/
namespace CharTwo.AffineGroup.IntegralHopf
open Symbol Symbol.Integral CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K L B A ι : Type} [Field K] [Infinite K] [AddCommGroup L]
  [CommRing B] [Algebra ℚ B] [CommRing A] [Algebra K A]
  {H : AffineGroup ℚ B} {G : AffineGroup K A} {r : ℕ}
  {D : Model K L B A ι} {T₀ : H.Torus r} {T : G.Torus r}
  (h : IntegralHopf D T₀ T) (sep : Function.Injective H.regular)
  (height : Lattice r → ℤ)

include h sep in
theorem no_new_weight (a : L) (i : Lattice r × Lattice r)
    (hz : ∀ g, (biSplit T₀ height).proj i (H.biaction g (D.q a)) = 0)
    (g : G.Point K × G.Point K) :
    (biSplit T height).proj i (G.biaction g (D.red a)) = 0 := by
  obtain ⟨J,s,x,y,z,hq,hr⟩ := h.both a
  choose w hw using fun j => h.both_projection height (z j) i
  have hu : ∀ p q, ∑ j ∈ s,
      (H.regular (D.q (x j)) p * H.regular (D.q (y j)) q) • D.q (w j) = 0 := by
    intro p q
    have he := hz (p,q)
    rw [hq,map_sum] at he
    simp only [map_smul,fun j => (hw j).1] at he
    exact he
  rcases g with ⟨g,t⟩
  rw [hr,map_sum]
  simp only [map_smul,fun j => (hw j).2]
  exact D.transfer_two H.regular.toLinearMap sep s x y w hu g.eval.toLinearMap t.eval.toLinearMap

include h sep in
theorem preserves {m : ℤ} {a : L} (ha : D.q a ∈ (biSplit T₀ height).level m) :
    D.red a ∈ (biSplit T height).level m :=
  fun g i hi => h.no_new_weight sep height a i (fun p => ha p i hi) g

variable [CharP K 2]

include h sep in
theorem stage_rank (m : ℤ) [Module.Finite K ((biSplit T height).level m)]
    (U : Submodule ℚ B) [Module.Finite ℚ U] (hU : U ≤ (biSplit T₀ height).level m) :
    Module.finrank ℚ U ≤ Module.finrank K ((biSplit T height).level m) :=
  D.reduction_rank U _ fun _ hx => h.preserves sep height (hU hx)

variable {F : G.Flag} {d : F.Data} {S : H.Torus F.rank}

theorem ordinary_rank (h : IntegralHopf D S F.T) (sep : Function.Injective H.regular)
    (d : F.Data) (m : ℕ) [Module.Finite K (d.ordinaryStage m)]
    (U : Submodule ℚ B) [Module.Finite ℚ U]
    (hU : U ≤ (biSplit S d.properHeight).level (heightCut m)) :
    Module.finrank ℚ U ≤ Module.finrank K (d.ordinaryStage m) := by
  let : Module.Finite K ((biSplit F.T d.properHeight).level (heightCut m)) :=
    inferInstanceAs (Module.Finite K (d.ordinaryStage m))
  exact h.stage_rank sep d.properHeight (heightCut m) U hU

variable [Algebra.FiniteType K A]

/-- A sufficient characteristic-zero input. This formulation leaves
the generic coefficient spaces and the equality of ordinary dimensions
explicit. -/
theorem lower (h : IntegralHopf D S F.T) (sep : Function.Injective H.regular)
    (R : d.RootGroups) (hp : d.PositiveHeights)
    (w : d.Representative) (hd : w.Dense) (ho : d.Opposes) (e : d.Expansion)
    (generic : ∀ m, ∃ U : Submodule ℚ B, Module.Finite ℚ U ∧
      U ≤ (biSplit S d.properHeight).level (heightCut m) ∧
      ∑ n ∈ Finset.range m, d.ordinarySize n ≤ Module.finrank ℚ U) : d.OrdinaryLower := by
  intro m
  obtain ⟨U,hf,hU,hr⟩ := generic m
  let := (R.ordinaryUpper hp w hd ho e m).1
  exact hr.trans (h.ordinary_rank sep d m U hU)

end
end CharTwo.AffineGroup.IntegralHopf
