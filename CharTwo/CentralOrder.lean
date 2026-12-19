import CharTwo.CentralImages
import CharTwo.ComparisonActions

/-!
# Order strictness and associated-graded central descent

Formalizes the subsection "Descending the order of a representative" of `central.tex`:
for any central isogeny `π : L → G` between connected reductive affine groups over an
algebraically closed field `K` of characteristic two:
1. `π.pullOrderSum` and `π.pullGrT` are injective `K`-algebra homomorphisms.
2. The order filtration on `G.T` is strictly induced from `L.T`:
   `∀ q : ℤ, ∀ x : G.T, π.pullT x ∈ L.orderAt q ↔ x ∈ G.orderAt q`
   (and `∀ n : ℕ, ∀ x : G.T, π.pullT x ∈ L.F n ↔ x ∈ G.F n`).
3. Both induced actions on `L.OrderSum` and `L.GrT` factor uniquely through
   `L.relativeFrobenius`, and `π.pullOrderSum` / `π.pullGrT` identify `G.OrderSum` and
   `G.GrT` with the scheme-theoretic `C^{(1)}`-invariants of `L.OrderSum` and `L.GrT`,
   compatibly with the symbol isomorphism `gr_F T ≃ FirstExt`.
-/
namespace CharTwo.AffineGroup
open CharTwo.Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B C D : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]

section TransportFrobenius
variable [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  {L : AffineGroup K A}

/-- Transporting a Frobenius-factored action across a `RationalIso`. -/
private theorem rationalIso_frobenius_factor (s : L.Smooth)
    {X : L.AlgebraAction C} {X' : L.AlgebraAction D} {e : C ≃ₐ[K] D}
    (hiso : RationalIso X X' e)
    (hX' : ∃! Y' : L.frobeniusTwist.AlgebraAction D,
      X'.Over Y' L.relativeFrobenius (AlgHom.id K D)) :
    ∃! Y : L.frobeniusTwist.AlgebraAction C,
      X.Over Y L.relativeFrobenius (AlgHom.id K C) := by
  obtain ⟨Y', hY', _⟩ := hX'
  have hρ (c : C) :
      X.ρ c = Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id K A) (X'.ρ (e c)) := by
    have h1 := AlgebraAction.equivariant_iff.mp hiso.backward (e c)
    simpa using h1
  -- Build `Y` on `C` by transporting `Y'` along `e`.
  let ρY : C →ₐ[K] C ⊗[K] Relative.Twist K A :=
    (Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id K (Relative.Twist K A))).comp
      (Y'.ρ.comp e.toAlgHom)
  have hact (R : Type) [CommRing R] [Algebra K R] (p : C →ₐ[K] R)
      (g : L.frobeniusTwist.Point R) :
      actValue ρY p g = (Y'.point (p.comp e.symm.toAlgHom) g).comp e.toAlgHom := by
    apply AlgHom.ext
    intro c
    change Algebra.TensorProduct.productMap p g.eval
      (Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id K (Relative.Twist K A))
        (Y'.ρ (e c))) =
      Algebra.TensorProduct.productMap (p.comp e.symm.toAlgHom) g.eval (Y'.ρ (e c))
    generalize Y'.ρ (e c) = t
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul d a =>
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.productMap_apply_tmul,
        AlgHom.id_apply, AlgHom.comp_apply]
  let Y : L.frobeniusTwist.AlgebraAction C :=
    { ρ := ρY
      one := fun {R} _ _ p => by
        rw [hact, Y'.point_one]
        apply AlgHom.ext
        intro c
        simp
      mul := fun {R} _ _ p g h => by
        rw [hact, hact, Y'.point_mul]
        have hcomp : ((Y'.point (p.comp e.symm.toAlgHom) g).comp e.toAlgHom).comp e.symm.toAlgHom =
            Y'.point (p.comp e.symm.toAlgHom) g := by
          apply AlgHom.ext
          intro d
          simp
        rw [hact, hcomp] }
  have hOver : X.Over Y L.relativeFrobenius (AlgHom.id K C) := by
    apply AlgebraAction.over_id_iff.mpr
    intro c
    rw [hρ c]
    have hY'eq := AlgebraAction.over_id_iff.mp hY' (e c)
    rw [← hY'eq]
    change Algebra.TensorProduct.map (AlgHom.id K C) L.relativeFrobenius.pull
        (Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id K (Relative.Twist K A))
          (Y'.ρ (e c))) =
      Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id K A)
        (Algebra.TensorProduct.map (AlgHom.id K D) L.relativeFrobenius.pull (Y'.ρ (e c)))
    generalize Y'.ρ (e c) = t
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul d a =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hf : Representation.FactorsFrobenius X.rep :=
    (X.frobenius_factor_iff s).mpr ⟨Y, hOver, fun Z hZ => by
      apply AlgebraAction.equal_of_coaction
      apply AlgHom.ext
      intro c
      apply AlgebraAction.liftRight_inj C _ (L.relativeFrobenius_injective s)
      rw [AlgebraAction.over_id_iff.mp hZ, AlgebraAction.over_id_iff.mp hOver]⟩
  exact (X.frobenius_factor_iff s).mp hf

/-- A `RationalIso` between Frobenius-factored `L`-actions descends to an equivariant map
for the factored `L^{(1)}`-actions. -/
private theorem rationalIso_frobenius_equivariant (s : L.Smooth)
    {X : L.AlgebraAction C} {X' : L.AlgebraAction D} {e : C ≃ₐ[K] D}
    (hiso : RationalIso X X' e)
    {Y : L.frobeniusTwist.AlgebraAction C} {Y' : L.frobeniusTwist.AlgebraAction D}
    (hY : X.Over Y L.relativeFrobenius (AlgHom.id K C))
    (hY' : X'.Over Y' L.relativeFrobenius (AlgHom.id K D)) :
    Y.Equivariant Y' e.toAlgHom := by
  apply AlgebraAction.equivariant_iff.mpr
  intro c
  apply AlgebraAction.liftRight_inj D _ (L.relativeFrobenius_injective s)
  have h1 := AlgebraAction.over_id_iff.mp hY' (e c)
  have h2 := AlgebraAction.over_id_iff.mp hY c
  have h3 := AlgebraAction.equivariant_iff.mp hiso.forward c
  rw [AlgEquiv.coe_toAlgHom, h1]
  rw [AlgEquiv.coe_toAlgHom] at h3
  rw [h3, ← h2]
  change Algebra.TensorProduct.map e.toAlgHom (AlgHom.id K A)
      (Algebra.TensorProduct.map (AlgHom.id K C) L.relativeFrobenius.pull (Y.ρ c)) =
    Algebra.TensorProduct.map (AlgHom.id K D) L.relativeFrobenius.pull
      (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id K (Relative.Twist K A)) (Y.ρ c))
  generalize Y.ρ c = t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x a => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

end TransportFrobenius

/-- The induced `L`-action on `L.OrderSum` factors uniquely through `L.relativeFrobenius`. -/
theorem Reductive.orderSum_frobenius {L : AffineGroup K A} (redL : L.Reductive)
    {X : L.AlgebraAction L.OrderSum}
    (hX : RationalIso X L.extAction redL.orderSumSymbol) :
    ∃! Y : L.frobeniusTwist.AlgebraAction L.OrderSum,
      X.Over Y L.relativeFrobenius (AlgHom.id K L.OrderSum) :=
  rationalIso_frobenius_factor redL.smooth hX (Direct.comparison redL).ext_frobenius

/-- The induced `L`-action on `L.GrT` factors uniquely through `L.relativeFrobenius`. -/
theorem Reductive.grT_frobenius {L : AffineGroup K A} (redL : L.Reductive) :
    ∃! Y : L.frobeniusTwist.AlgebraAction L.GrT,
      redL.comparisonActions.graded.Over Y L.relativeFrobenius (AlgHom.id K L.GrT) :=
  rationalIso_frobenius_factor redL.smooth (redL.compatible redL.maps redL.comparisonActions).symbol
    (Direct.comparison redL).ext_frobenius

section OrderDescent
variable [IsAlgClosed K]
variable {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G} (hπ : CentralIsogeny π)
include hπ

namespace CentralIsogeny

/-- Pullback on the external associated graded ring `OrderSum` is injective. -/
theorem pullOrderSum_injective (redL : L.Reductive) (redG : G.Reductive) :
    Function.Injective π.pullOrderSum := by
  intro x y hxy
  apply redG.orderSumSymbol.injective
  apply hπ.pullExt_injective redL redG
  rw [← redL.orderSumSymbol_natural redG π x, ← redL.orderSumSymbol_natural redG π y, hxy]

/-- Pullback on the associated graded ring `GrT` is injective. -/
theorem pullGrT_injective (redL : L.Reductive) (redG : G.Reductive) :
    Function.Injective π.pullGrT := by
  intro x y hxy
  apply G.orderSumEquiv.symm.injective
  apply hπ.pullOrderSum_injective redL redG
  apply L.orderSumEquiv.injective
  rw [π.orderSum_natural, π.orderSum_natural, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply, hxy]

/-- Order strictness on the `ℕ`-indexed filtration: `π.pullT x ∈ L.F n ↔ x ∈ G.F n`. -/
theorem pullT_strict_F (redL : L.Reductive) (redG : G.Reductive) (n : ℕ) (x : G.T) :
    π.pullT x ∈ L.F n ↔ x ∈ G.F n := by
  refine ⟨?_, π.pullT_mem⟩
  induction n with
  | zero => exact fun _ => mem_zero G.F x
  | succ n ih =>
    intro h
    have hx : x ∈ G.F n := ih (Filtration.down (W := L.F) (Nat.le_succ n) h)
    apply (term_eq_zero_iff G.F hx).mp
    apply hπ.pullGrT_injective redL redG
    rw [π.pullGrT_term, map_zero]
    exact (term_eq_zero_iff L.F _).mpr h

/-- Order strictness (`central.tex`, "Descending the order of a representative"):
for every `q : ℤ` and `x : G.T`, `π.pullT x ∈ L.orderAt q ↔ x ∈ G.orderAt q`,
i.e. `F^q T_G = T_G ∩ F^q T_L`. -/
theorem pullT_strict_orderAt (redL : L.Reductive) (redG : G.Reductive) (q : ℤ) (x : G.T) :
    π.pullT x ∈ L.orderAt q ↔ x ∈ G.orderAt q :=
  hπ.pullT_strict_F redL redG q.toNat x

/-- Ideal form of order strictness: `F^q T_G = (F^q T_L).comap π.pullT`. -/
theorem pullT_comap_orderAt (redL : L.Reductive) (redG : G.Reductive) (q : ℤ) :
    (L.orderAt q).comap π.pullT.toRingHom = G.orderAt q :=
  Ideal.ext fun x => hπ.pullT_strict_orderAt redL redG q x

/-- Associated-graded central descent on `OrderSum`:
`π.pullOrderSum.range = (L.OrderSum)^{ker(π^{(1)})}`. -/
theorem pullOrderSum_range_eq (redL : L.Reductive) (redG : G.Reductive)
    {X : L.AlgebraAction L.OrderSum}
    (hX : RationalIso X L.extAction redL.orderSumSymbol)
    {Y : L.frobeniusTwist.AlgebraAction L.OrderSum}
    (hy : X.Over Y L.relativeFrobenius (AlgHom.id K L.OrderSum)) :
    π.pullOrderSum.range = π.frobeniusTwist.kernelFixed Y := by
  obtain ⟨YExt, hYExt, _⟩ := (Direct.comparison redL).ext_frobenius
  have hsym_eq : Y.Equivariant YExt redL.orderSumSymbol.toAlgHom :=
    rationalIso_frobenius_equivariant redL.smooth hX hy hYExt
  ext z
  rw [π.frobeniusTwist.mem_kernelFixed_of_injective redL.orderSumSymbol.injective hsym_eq z,
    ← hπ.pullExt_range_eq redL redG hYExt]
  simp only [AlgHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨redG.orderSumSymbol x, (redL.orderSumSymbol_natural redG π x).symm⟩
  · rintro ⟨u, hu⟩
    refine ⟨redG.orderSumSymbol.symm u, redL.orderSumSymbol.injective ?_⟩
    rw [redL.orderSumSymbol_natural redG π, AlgEquiv.apply_symm_apply]
    exact hu

/-- Associated-graded central descent on `GrT`:
`π.pullGrT.range = (L.GrT)^{ker(π^{(1)})}`. -/
theorem pullGrT_range_eq (redL : L.Reductive) (redG : G.Reductive)
    {Y : L.frobeniusTwist.AlgebraAction L.GrT}
    (hy : redL.comparisonActions.graded.Over Y L.relativeFrobenius (AlgHom.id K L.GrT)) :
    π.pullGrT.range = π.frobeniusTwist.kernelFixed Y := by
  obtain ⟨YExt, hYExt, _⟩ := (Direct.comparison redL).ext_frobenius
  have hsym := (redL.compatible redL.maps redL.comparisonActions).symbol
  have hsym_eq : Y.Equivariant YExt redL.maps.symbol.toAlgHom :=
    rationalIso_frobenius_equivariant redL.smooth hsym hy hYExt
  have hnat := (redL.rational_natural redG π redL.maps redG.maps).squares.symbol
  ext z
  rw [π.frobeniusTwist.mem_kernelFixed_of_injective redL.maps.symbol.injective hsym_eq z,
    ← hπ.pullExt_range_eq redL redG hYExt]
  simp only [AlgHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨redG.maps.symbol x, (hnat x).symm⟩
  · rintro ⟨u, hu⟩
    refine ⟨redG.maps.symbol.symm u, redL.maps.symbol.injective ?_⟩
    rw [hnat, AlgEquiv.apply_symm_apply]
    exact hu

/-- Packaged associated-graded isomorphism `G.OrderSum ≃ₐ[K] (L.OrderSum)^{C^{(1)}}`. -/
def pullOrderSumEquiv (redL : L.Reductive) (redG : G.Reductive)
    {X : L.AlgebraAction L.OrderSum}
    (hX : RationalIso X L.extAction redL.orderSumSymbol)
    {Y : L.frobeniusTwist.AlgebraAction L.OrderSum}
    (hy : X.Over Y L.relativeFrobenius (AlgHom.id K L.OrderSum)) :
    G.OrderSum ≃ₐ[K] π.frobeniusTwist.kernelFixed Y :=
  (AlgEquiv.ofInjective π.pullOrderSum (hπ.pullOrderSum_injective redL redG)).trans
    (Subalgebra.equivOfEq _ _ (hπ.pullOrderSum_range_eq redL redG hX hy))

/-- Packaged associated-graded isomorphism `G.GrT ≃ₐ[K] (L.GrT)^{C^{(1)}}`. -/
def pullGrTEquiv (redL : L.Reductive) (redG : G.Reductive)
    {Y : L.frobeniusTwist.AlgebraAction L.GrT}
    (hy : redL.comparisonActions.graded.Over Y L.relativeFrobenius (AlgHom.id K L.GrT)) :
    G.GrT ≃ₐ[K] π.frobeniusTwist.kernelFixed Y :=
  (AlgEquiv.ofInjective π.pullGrT (hπ.pullGrT_injective redL redG)).trans
    (Subalgebra.equivOfEq _ _ (hπ.pullGrT_range_eq redL redG hy))

/-- Compatibility of `pullOrderSumEquiv` with `pullExtEquiv` and the symbol isomorphisms. -/
theorem pullOrderSumEquiv_symbol (redL : L.Reductive) (redG : G.Reductive)
    {X : L.AlgebraAction L.OrderSum}
    (hX : RationalIso X L.extAction redL.orderSumSymbol)
    {Y : L.frobeniusTwist.AlgebraAction L.OrderSum}
    (hy : X.Over Y L.relativeFrobenius (AlgHom.id K L.OrderSum))
    {YExt : L.frobeniusTwist.AlgebraAction L.FirstExt}
    (hyExt : L.extAction.Over YExt L.relativeFrobenius (AlgHom.id K L.FirstExt))
    (x : G.OrderSum) :
    redL.orderSumSymbol (hπ.pullOrderSumEquiv redL redG hX hy x).val =
      (hπ.pullExtEquiv redL redG hyExt (redG.orderSumSymbol x)).val :=
  redL.orderSumSymbol_natural redG π x

omit [Algebra.FiniteType K B] [IsAlgClosed K] in
/-- Unmodified `ker π`-action on `L.OrderSum` is trivial (in contrast to `C^{(1)}`-action). -/
theorem kernelFixed_orderSum (redL : L.Reductive) {X : L.AlgebraAction L.OrderSum}
    (hX : RationalIso X L.extAction redL.orderSumSymbol) :
    π.kernelFixed X = ⊤ := by
  ext z
  rw [π.mem_kernelFixed_of_injective redL.orderSumSymbol.injective hX.forward z,
    hπ.kernelFixed_ext redL]
  simp

omit [Algebra.FiniteType K B] [IsAlgClosed K] in
/-- Unmodified `ker π`-action on `L.GrT` is trivial (in contrast to `C^{(1)}`-action). -/
theorem kernelFixed_grT (redL : L.Reductive) :
    π.kernelFixed redL.comparisonActions.graded = ⊤ := by
  ext z
  rw [π.mem_kernelFixed_of_injective redL.maps.symbol.injective
      (redL.compatible redL.maps redL.comparisonActions).symbol.forward z,
    hπ.kernelFixed_ext redL]
  simp

end CentralIsogeny
end OrderDescent
end
end CharTwo.AffineGroup
