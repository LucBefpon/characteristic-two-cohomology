import CharTwo.CentralOrder
import CharTwo.SymbolPGL
import CharTwo.SymbolPGLCentralCharacter

/-!
# Concrete verification of general central descent on `SL₂ → PGL₂`

Verifies that the nonreduced central cover `PGL2.projection K : SL₂ → PGL₂`
(with scheme-theoretic kernel `μ₂`) satisfies `CentralIsogeny`, confirming
non-vacuity of the general central descent framework on an actual nonreduced
central kernel. Contrasts triviality of the unmodified conjugation `μ₂`-invariants
(`= ⊤`) with strict properness (`< ⊤`) of the untwisted `μ₂`-invariants and the
descended `μ₂^{(1)}`-invariants on all three cohomology rings `T`, `FirstExt`, and `H`.
-/
namespace CharTwo.PGL2
open AffineGroup MvPolynomial
noncomputable section
set_option autoImplicit false

variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] SL2.finite_type finite_type

/-- The central quotient `SL₂ → PGL₂` (with nonreduced scheme kernel `μ₂`) satisfies
the general `CentralIsogeny` predicate. -/
theorem projection_centralIsogeny : CentralIsogeny (projection K) where
  finite := by
    have halg : (projection K).pull.toRingHom.toAlgebra = (inferInstance : Algebra (B K) (A K)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [halg]
    exact finite K
  faithful := by
    change letI := (projection K).pull.toRingHom.toAlgebra; OrbitOpen.Faithful (B K) (A K)
    have halg : (projection K).pull.toRingHom.toAlgebra = (inferInstance : Algebra (B K) (A K)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [halg]
    exact AffineGroup.faithful_of_monomorphism (faithfully_flat K)
  central R _ _ c hc := by
    have hmem : c ∈ ((projection K).point (R := R)).ker := MonoidHom.mem_ker.mpr hc
    rwa [kernel_center K] at hmem

/-- General `Hom.kernelFixed` agrees with `PGL2.centerFixed` for any `SL₂`-action. -/
theorem projection_kernelFixed_eq_centerFixed {C : Type} [CommRing C] [Algebra K C]
    (X : (S K).AlgebraAction C) :
    (projection K).kernelFixed X = centerFixed X := rfl

/-- The unmodified conjugation action of `ker(SL₂ → PGL₂) = μ₂` is trivial on
`T`, `FirstExt`, and `H` (all scheme-theoretic `μ₂`-invariants equal `⊤`). -/
theorem projection_unmodified_top :
    (projection K).kernelFixed (S K).tateAction = ⊤ ∧
    (projection K).kernelFixed (S K).extAction = ⊤ ∧
    (projection K).kernelFixed (S K).cupAction = ⊤ :=
  ⟨(projection_centralIsogeny K).kernelFixed_tate (SL2.reductive K),
   (projection_centralIsogeny K).kernelFixed_ext (SL2.reductive K),
   (projection_centralIsogeny K).kernelFixed_cup (SL2.reductive K)⟩

/-- On `SL₂ → PGL₂`, the pullback ranges on `T`, `FirstExt`, and `H` are strictly proper
subalgebras (`< ⊤`), witnessed by the degree-one generator `X 0`. -/
theorem projection_ranges_proper :
    (projection K).pullT.range < ⊤ ∧
    (projection K).pullExt.range < ⊤ ∧
    (projection K).pullH.range < ⊤ := by
  have hX0 : X (0 : Fin 2) ∉ E K := fun h =>
    X_ne_zero (R := K) (0 : Fin 2) (odd_zero K odd_one (isHomogeneous_X K 0) h)
  refine ⟨lt_top_iff_ne_top.mpr fun h => hX0 ?_,
    lt_top_iff_ne_top.mpr fun h => hX0 ?_,
    lt_top_iff_ne_top.mpr fun h => hX0 ?_⟩
  · have hmem : SL2.tate K (X 0) ∈ (projection K).pullT.range := by rw [h]; trivial
    obtain ⟨z, hz⟩ := hmem
    change (projection K).pullT z = SL2.tate K (X 0) at hz
    rw [pullT K z] at hz
    exact (SL2.tate K).injective hz ▸ (tate K z).property
  · have hmem : SL2.cohomology K (X 0) ∈ (projection K).pullExt.range := by rw [h]; trivial
    exact (pullExt_range K (X 0)).mp hmem
  · have hmem : SL2.cup K (X 0) ∈ (projection K).pullH.range := by rw [h]; trivial
    obtain ⟨z, hz⟩ := hmem
    change (projection K).pullH z = SL2.cup K (X 0) at hz
    rw [pullH K z] at hz
    exact (SL2.cup K).injective hz ▸ (cup K z).property

private theorem untwist_range_lt_top {C D : Type} [CommRing C] [Algebra K C]
    [CommRing D] [Algebra K D] (f : C →ₐ[K] D) (hf : f.range < ⊤) :
    (Untwist.extend f).range < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun h => (lt_top_iff_ne_top.mp hf) ?_
  rw [eq_top_iff]
  intro y _
  have hmem : Untwist.of K D y ∈ (Untwist.extend f).range := by rw [h]; trivial
  obtain ⟨x, hx⟩ := hmem
  exact ⟨Untwist.val x, (Untwist.of K D).injective hx⟩

section AlgClosed
variable [IsAlgClosed K]

private theorem projection_untwisted_proper_T :
    (projection K).kernelFixed ((S K).tateUntwist (SL2.reductive K).smooth) < ⊤ :=
  (projection_centralIsogeny K).pullT_untwist_range (SL2.reductive K) (reductive K) ▸
    untwist_range_lt_top K (projection K).pullT (projection_ranges_proper K).1

private theorem projection_untwisted_proper_Ext :
    (projection K).kernelFixed ((S K).extUntwist (SL2.reductive K).smooth) < ⊤ :=
  (projection_centralIsogeny K).pullExt_untwist_range (SL2.reductive K) (reductive K) ▸
    untwist_range_lt_top K (projection K).pullExt (projection_ranges_proper K).2.1

private theorem projection_untwisted_proper_H :
    (projection K).kernelFixed ((S K).cupUntwist (SL2.reductive K).smooth) < ⊤ :=
  (projection_centralIsogeny K).pullH_untwist_range (SL2.reductive K) (reductive K) ▸
    untwist_range_lt_top K (projection K).pullH (projection_ranges_proper K).2.2

/-- Contrast on `SL₂ → PGL₂`: whereas unmodified `μ₂`-invariants are all `⊤`, the
untwisted `μ₂`-invariants of `T^{(-1)}`, `FirstExt^{(-1)}`, and `H^{(-1)}` are strictly
proper subalgebras equal to the untwisted pullback images from `PGL₂`. -/
theorem projection_untwisted_proper :
    (projection K).kernelFixed ((S K).tateUntwist (SL2.reductive K).smooth) < ⊤ ∧
    (projection K).kernelFixed ((S K).extUntwist (SL2.reductive K).smooth) < ⊤ ∧
    (projection K).kernelFixed ((S K).cupUntwist (SL2.reductive K).smooth) < ⊤ :=
  ⟨projection_untwisted_proper_T K,
   projection_untwisted_proper_Ext K,
   projection_untwisted_proper_H K⟩

private theorem projection_frobenius_proper_T
    {YT : (S K).frobeniusTwist.AlgebraAction (S K).T}
    (hYT : (S K).tateAction.Over YT (S K).relativeFrobenius (AlgHom.id K (S K).T)) :
    (projection K).frobeniusTwist.kernelFixed YT < ⊤ :=
  (projection_centralIsogeny K).pullT_range_eq (SL2.reductive K) (reductive K) hYT ▸
    (projection_ranges_proper K).1

private theorem projection_frobenius_proper_Ext
    {YE : (S K).frobeniusTwist.AlgebraAction (S K).FirstExt}
    (hYE : (S K).extAction.Over YE (S K).relativeFrobenius (AlgHom.id K (S K).FirstExt)) :
    (projection K).frobeniusTwist.kernelFixed YE < ⊤ :=
  (projection_centralIsogeny K).pullExt_range_eq (SL2.reductive K) (reductive K) hYE ▸
    (projection_ranges_proper K).2.1

private theorem projection_frobenius_proper_H
    {YH : (S K).frobeniusTwist.AlgebraAction (S K).H}
    (hYH : (S K).cupAction.Over YH (S K).relativeFrobenius (AlgHom.id K (S K).H)) :
    (projection K).frobeniusTwist.kernelFixed YH < ⊤ :=
  (projection_centralIsogeny K).pullH_range_eq (SL2.reductive K) (reductive K) hYH ▸
    (projection_ranges_proper K).2.2

/-- Contrast on `SL₂ → PGL₂` for the descended `μ₂^{(1)}`-actions: for every Frobenius
descent `Y_T`, `Y_Ext`, `Y_H` of the actions on `T`, `FirstExt`, `H`, the `μ₂^{(1)}`-invariants
equal the pullback ranges from `PGL₂` and are strictly proper (`< ⊤`). -/
theorem projection_frobenius_proper
    {YT : (S K).frobeniusTwist.AlgebraAction (S K).T}
    (hYT : (S K).tateAction.Over YT (S K).relativeFrobenius (AlgHom.id K (S K).T))
    {YE : (S K).frobeniusTwist.AlgebraAction (S K).FirstExt}
    (hYE : (S K).extAction.Over YE (S K).relativeFrobenius (AlgHom.id K (S K).FirstExt))
    {YH : (S K).frobeniusTwist.AlgebraAction (S K).H}
    (hYH : (S K).cupAction.Over YH (S K).relativeFrobenius (AlgHom.id K (S K).H)) :
    (projection K).frobeniusTwist.kernelFixed YT < ⊤ ∧
    (projection K).frobeniusTwist.kernelFixed YE < ⊤ ∧
    (projection K).frobeniusTwist.kernelFixed YH < ⊤ :=
  ⟨projection_frobenius_proper_T K hYT,
   projection_frobenius_proper_Ext K hYE,
   projection_frobenius_proper_H K hYH⟩

/-- General central-descent order strictness instantiated on `SL₂ → PGL₂`. -/
theorem projection_order_strict (q : ℤ) (x : (group K).T) :
    (projection K).pullT x ∈ (S K).orderAt q ↔ x ∈ (group K).orderAt q :=
  (projection_centralIsogeny K).pullT_strict_orderAt (SL2.reductive K) (reductive K) q x

end AlgClosed
end
end CharTwo.PGL2
