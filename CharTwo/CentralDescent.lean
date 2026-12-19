import CharTwo.CentralOrder
import CharTwo.CentralProduct
import CharTwo.CentralPGL

/-!
# Section 8: General central descent (`central.tex`)

Umbrella statement and theorem `CharTwo.centralDescent` packaging all four
components of Section 8 ("Central descent") over an algebraically closed
field `K` of characteristic two:
1. Proposition `prop:centralimages` (`eq:images`) for any `CentralIsogeny`
   `π : L.Hom G` between connected reductive groups (including nonreduced
   finite central diagonalizable scheme kernels `C = ker π`): injectivity of
   `π.pullT`, `π.pullExt`, `π.pullH`; identification of their images with
   scheme-theoretic `C^{(1)}`-invariants (and untwisted `C`-invariants); and
   triviality (`= ⊤`) of the unmodified conjugation `C`-invariants.
2. Order strictness `∀ q x, π.pullT x ∈ L.orderAt q ↔ x ∈ G.orderAt q` and
   associated-graded descent `gr_F T_G ≃ (gr_F T_L)^{C^{(1)}}` compatible
   with the symbol isomorphism.
3. Split torus vanishing (`H_Z ≃ₐ[K] K`, `FirstExt_Z ≃ₐ[K] K`, `T_Z ≃ₐ[K] K`,
   `orderAt q = ⊥` for `q > 0`) and product reduction `G × Z → G` with
   inverse unit-section `G → G × Z` preserving `T`, `OrderSum`, `GrT`,
   `FirstExt`, `H`, and all filtration ideals `orderAt q`.
4. Concrete instantiation on the nonreduced `μ₂`-isogeny `SL₂ → PGL₂`,
   confirming non-vacuity and strict separation between unmodified `= ⊤`
   and descended `μ₂^{(1)}` / untwisted `μ₂`-invariants `< ⊤`.
-/
namespace CharTwo
open AffineGroup
noncomputable section
set_option autoImplicit false
attribute [local instance] SL2.finite_type PGL2.finite_type

/-- Umbrella specification of Section 8 ("Central descent", `central.tex`) over an
algebraically closed field `K` of characteristic two. -/
structure CentralDescentStatement (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] : Prop where
  /-- Proposition `prop:centralimages` (`eq:images`): for any central isogeny between
  connected reductive groups, pullback on `T`, `FirstExt`, `H` is injective with image
  equal to scheme-theoretic `C^{(1)}`-invariants (equivalently untwisted `C`-invariants),
  whereas unmodified conjugation `C`-invariants are all `⊤`. -/
  images :
    ∀ {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
      {L : AffineGroup K A} {G : AffineGroup K B}
      (redL : L.Reductive) (_redG : G.Reductive)
      (π : L.Hom G), CentralIsogeny π →
      Function.Injective π.pullT ∧
      Function.Injective π.pullExt ∧
      Function.Injective π.pullH ∧
      (Untwist.extend π.pullT).range = π.kernelFixed (L.tateUntwist redL.smooth) ∧
      (Untwist.extend π.pullExt).range = π.kernelFixed (L.extUntwist redL.smooth) ∧
      (Untwist.extend π.pullH).range = π.kernelFixed (L.cupUntwist redL.smooth) ∧
      (∀ {Y : L.frobeniusTwist.AlgebraAction L.T},
        L.tateAction.Over Y L.relativeFrobenius (AlgHom.id K L.T) →
        π.pullT.range = π.frobeniusTwist.kernelFixed Y) ∧
      (∀ {Y : L.frobeniusTwist.AlgebraAction L.FirstExt},
        L.extAction.Over Y L.relativeFrobenius (AlgHom.id K L.FirstExt) →
        π.pullExt.range = π.frobeniusTwist.kernelFixed Y) ∧
      (∀ {Y : L.frobeniusTwist.AlgebraAction L.H},
        L.cupAction.Over Y L.relativeFrobenius (AlgHom.id K L.H) →
        π.pullH.range = π.frobeniusTwist.kernelFixed Y) ∧
      π.kernelFixed L.tateAction = ⊤ ∧
      π.kernelFixed L.extAction = ⊤ ∧
      π.kernelFixed L.cupAction = ⊤
  /-- Order strictness (`F^q T_G = T_G ∩ F^q T_L`) and associated-graded descent
  compatible with the symbol isomorphism. -/
  order_and_graded :
    ∀ {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
      {L : AffineGroup K A} {G : AffineGroup K B}
      (redL : L.Reductive) (redG : G.Reductive)
      (π : L.Hom G), CentralIsogeny π →
      (∀ (q : ℤ) (x : G.T), π.pullT x ∈ L.orderAt q ↔ x ∈ G.orderAt q) ∧
      Function.Injective π.pullOrderSum ∧
      Function.Injective π.pullGrT ∧
      (∀ {Y : L.frobeniusTwist.AlgebraAction L.GrT},
        redL.comparisonActions.graded.Over Y L.relativeFrobenius (AlgHom.id K L.GrT) →
        π.pullGrT.range = π.frobeniusTwist.kernelFixed Y) ∧
      (∀ {X : L.AlgebraAction L.OrderSum},
        RationalIso X L.extAction redL.orderSumSymbol →
        ∀ {Y : L.frobeniusTwist.AlgebraAction L.OrderSum},
        X.Over Y L.relativeFrobenius (AlgHom.id K L.OrderSum) →
        π.pullOrderSum.range = π.frobeniusTwist.kernelFixed Y) ∧
      (∀ x : G.OrderSum,
        redL.orderSumSymbol (π.pullOrderSum x) = π.pullExt (redG.orderSumSymbol x))
  /-- Split torus vanishing (`G_m^n` and any smooth split torus) and product reduction
  `G × Z → G` with inverse section `G → G × Z` preserving all cohomology rings and
  order filtrations. -/
  torus_and_product :
    (∀ n : ℕ,
      letI := splitTorus_finiteType K n
      (splitTorus K n).Reductive ∧
      (splitTorus K n).IsSplitTorus ∧
      Nonempty ((splitTorus K n).H ≃ₐ[K] K) ∧
      Nonempty ((splitTorus K n).FirstExt ≃ₐ[K] K) ∧
      Nonempty ((splitTorus K n).T ≃ₐ[K] K) ∧
      ∀ q : ℤ, 0 < q → (splitTorus K n).orderAt q = ⊥) ∧
    (∀ {A₁ A₂ : Type} [CommRing A₁] [Algebra K A₁] [Algebra.FiniteType K A₁]
      [CommRing A₂] [Algebra K A₂] [Algebra.FiniteType K A₂]
      (G : AffineGroup K A₁) (Z : AffineGroup K A₂)
      (_redG : G.Reductive) (_redZ : Z.Reductive) (_hZ : Z.IsSplitTorus),
      letI := tensor_finiteType (K := K) (A₁ := A₁) (A₂ := A₂)
      (prodGroup G Z).Reductive ∧
      (fstHom G Z).pullT.comp (inclLeft G Z).pullT = AlgHom.id K (prodGroup G Z).T ∧
      (inclLeft G Z).pullT.comp (fstHom G Z).pullT = AlgHom.id K G.T ∧
      (∀ (q : ℤ) (x : G.T), (fstHom G Z).pullT x ∈ (prodGroup G Z).orderAt q ↔ x ∈ G.orderAt q) ∧
      (fstHom G Z).pullOrderSum.comp (inclLeft G Z).pullOrderSum =
        AlgHom.id K (prodGroup G Z).OrderSum ∧
      (inclLeft G Z).pullOrderSum.comp (fstHom G Z).pullOrderSum = AlgHom.id K G.OrderSum ∧
      (fstHom G Z).pullGrT.comp (inclLeft G Z).pullGrT = AlgHom.id K (prodGroup G Z).GrT ∧
      (inclLeft G Z).pullGrT.comp (fstHom G Z).pullGrT = AlgHom.id K G.GrT ∧
      (fstHom G Z).pullExt.comp (inclLeft G Z).pullExt = AlgHom.id K (prodGroup G Z).FirstExt ∧
      (inclLeft G Z).pullExt.comp (fstHom G Z).pullExt = AlgHom.id K G.FirstExt ∧
      (fstHom G Z).pullH.comp (inclLeft G Z).pullH = AlgHom.id K (prodGroup G Z).H ∧
      (inclLeft G Z).pullH.comp (fstHom G Z).pullH = AlgHom.id K G.H)
  /-- Non-vacuity on the nonreduced `μ₂`-cover `SL₂ → PGL₂`, contrasting unmodified
  `μ₂`-invariants (`= ⊤`) with untwisted `μ₂`- and descended `μ₂^{(1)}`-invariants (`< ⊤`). -/
  sl2_to_pgl2 :
    CentralIsogeny (PGL2.projection K) ∧
    (PGL2.projection K).kernelFixed (SL2.group K).tateAction = ⊤ ∧
    (PGL2.projection K).kernelFixed (SL2.group K).extAction = ⊤ ∧
    (PGL2.projection K).kernelFixed (SL2.group K).cupAction = ⊤ ∧
    (PGL2.projection K).kernelFixed ((SL2.group K).tateUntwist (SL2.reductive K).smooth) < ⊤ ∧
    (PGL2.projection K).kernelFixed ((SL2.group K).extUntwist (SL2.reductive K).smooth) < ⊤ ∧
    (PGL2.projection K).kernelFixed ((SL2.group K).cupUntwist (SL2.reductive K).smooth) < ⊤ ∧
    (∀ {YT : (SL2.group K).frobeniusTwist.AlgebraAction (SL2.group K).T}
      (_hYT : (SL2.group K).tateAction.Over YT (SL2.group K).relativeFrobenius
        (AlgHom.id K (SL2.group K).T))
      {YE : (SL2.group K).frobeniusTwist.AlgebraAction (SL2.group K).FirstExt}
      (_hYE : (SL2.group K).extAction.Over YE (SL2.group K).relativeFrobenius
        (AlgHom.id K (SL2.group K).FirstExt))
      {YH : (SL2.group K).frobeniusTwist.AlgebraAction (SL2.group K).H}
      (_hYH : (SL2.group K).cupAction.Over YH (SL2.group K).relativeFrobenius
        (AlgHom.id K (SL2.group K).H)),
      (PGL2.projection K).frobeniusTwist.kernelFixed YT < ⊤ ∧
      (PGL2.projection K).frobeniusTwist.kernelFixed YE < ⊤ ∧
      (PGL2.projection K).frobeniusTwist.kernelFixed YH < ⊤)

private theorem centralDescent_sl2 (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    CentralIsogeny (PGL2.projection K) ∧
    (PGL2.projection K).kernelFixed (SL2.group K).tateAction = ⊤ ∧
    (PGL2.projection K).kernelFixed (SL2.group K).extAction = ⊤ ∧
    (PGL2.projection K).kernelFixed (SL2.group K).cupAction = ⊤ ∧
    (PGL2.projection K).kernelFixed ((SL2.group K).tateUntwist (SL2.reductive K).smooth) < ⊤ ∧
    (PGL2.projection K).kernelFixed ((SL2.group K).extUntwist (SL2.reductive K).smooth) < ⊤ ∧
    (PGL2.projection K).kernelFixed ((SL2.group K).cupUntwist (SL2.reductive K).smooth) < ⊤ ∧
    (∀ {YT : (SL2.group K).frobeniusTwist.AlgebraAction (SL2.group K).T}
      (_hYT : (SL2.group K).tateAction.Over YT (SL2.group K).relativeFrobenius
        (AlgHom.id K (SL2.group K).T))
      {YE : (SL2.group K).frobeniusTwist.AlgebraAction (SL2.group K).FirstExt}
      (_hYE : (SL2.group K).extAction.Over YE (SL2.group K).relativeFrobenius
        (AlgHom.id K (SL2.group K).FirstExt))
      {YH : (SL2.group K).frobeniusTwist.AlgebraAction (SL2.group K).H}
      (_hYH : (SL2.group K).cupAction.Over YH (SL2.group K).relativeFrobenius
        (AlgHom.id K (SL2.group K).H)),
      (PGL2.projection K).frobeniusTwist.kernelFixed YT < ⊤ ∧
      (PGL2.projection K).frobeniusTwist.kernelFixed YE < ⊤ ∧
      (PGL2.projection K).frobeniusTwist.kernelFixed YH < ⊤) :=
  ⟨PGL2.projection_centralIsogeny K,
   (PGL2.projection_unmodified_top K).1,
   (PGL2.projection_unmodified_top K).2.1,
   (PGL2.projection_unmodified_top K).2.2,
   (PGL2.projection_untwisted_proper K).1,
   (PGL2.projection_untwisted_proper K).2.1,
   (PGL2.projection_untwisted_proper K).2.2,
   fun {_} hYT {_} hYE {_} hYH => PGL2.projection_frobenius_proper K hYT hYE hYH⟩

/-- Complete verification of Section 8 ("Central descent", `central.tex`) over every
algebraically closed field `K` of characteristic two. -/
theorem centralDescent (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    CentralDescentStatement K where
  images redL redG _ hπ :=
    ⟨hπ.pullT_injective redL redG,
     hπ.pullExt_injective redL redG,
     hπ.pullH_injective redL redG,
     hπ.pullT_untwist_range redL redG,
     hπ.pullExt_untwist_range redL redG,
     hπ.pullH_untwist_range redL redG,
     fun hy => hπ.pullT_range_eq redL redG hy,
     fun hy => hπ.pullExt_range_eq redL redG hy,
     fun hy => hπ.pullH_range_eq redL redG hy,
     hπ.kernelFixed_tate redL,
     hπ.kernelFixed_ext redL,
     hπ.kernelFixed_cup redL⟩
  order_and_graded redL redG π hπ :=
    ⟨hπ.pullT_strict_orderAt redL redG,
     hπ.pullOrderSum_injective redL redG,
     hπ.pullGrT_injective redL redG,
     fun hy => hπ.pullGrT_range_eq redL redG hy,
     fun {_} hX {_} hy => hπ.pullOrderSum_range_eq redL redG hX hy,
     redL.orderSumSymbol_natural redG π⟩
  torus_and_product := by
    refine ⟨fun n => ?_, fun {A₁ A₂} _ _ _ _ _ _ G Z redG redZ hZ => ?_⟩
    · let := splitTorus_finiteType K n
      exact ⟨splitTorus_reductive K n, splitTorus_isSplitTorus K n,
        ⟨splitTorus_H_equiv (K := K) n⟩, ⟨splitTorus_FirstExt_equiv (K := K) n⟩,
        ⟨splitTorus_T_equiv (K := K) n⟩, fun q hq => splitTorus_orderAt_pos (K := K) n hq⟩
    · let := tensor_finiteType (K := K) (A₁ := A₁) (A₂ := A₂)
      let eT := prod_pullTEquiv G Z redZ.smooth hZ
      let eOS := prod_pullOrderSumEquiv G Z redZ.smooth hZ
      let eGr := prod_pullGrTEquiv G Z redZ.smooth hZ
      let eExt := prod_pullExtEquiv G Z redG redZ hZ
      let eH := prod_pullHEquiv G Z redG redZ hZ
      exact ⟨prodGroup_reductive redG redZ hZ,
        AlgHom.ext fun y => eT.apply_symm_apply y,
        AlgHom.ext fun x => eT.symm_apply_apply x,
        prod_orderAt_iff G Z redZ.smooth hZ,
        AlgHom.ext fun y => eOS.apply_symm_apply y,
        AlgHom.ext fun x => eOS.symm_apply_apply x,
        AlgHom.ext fun y => eGr.apply_symm_apply y,
        AlgHom.ext fun x => eGr.symm_apply_apply x,
        AlgHom.ext fun y => eExt.apply_symm_apply y,
        AlgHom.ext fun x => eExt.symm_apply_apply x,
        AlgHom.ext fun y => eH.apply_symm_apply y,
        AlgHom.ext fun x => eH.symm_apply_apply x⟩
  sl2_to_pgl2 := centralDescent_sl2 K

end
end CharTwo
