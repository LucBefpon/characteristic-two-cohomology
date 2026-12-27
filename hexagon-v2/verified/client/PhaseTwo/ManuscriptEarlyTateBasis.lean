import CharTwo.HighestCoefficients
import CharTwo.SymbolBiOrderMonomials
import CharTwo.SymbolIndexWeights

/-!
# The normalized monoid basis in Proposition 3.5

These vectors are the Tate classes of the manuscript's normalized
extremal matrix coefficients. The weight lines are intrinsically
one-dimensional. Evaluation at the chosen involution detects each class.
-/

namespace PhaseTwo.Manuscript.PeterWeyl
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Highest CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    (red : G.Reductive) (r : d.CascadeParameters)

def fixedCoefficient (i : d.Λ) : Frontier.Tate.fixedRing G.σ.toRingHom :=
  ⟨extremalCoeff red F d r i.val i.property.2,
    extremalCoeff_fixed_of_Γ red F d r i.property.1 i.property.2⟩

def coefficientClass (i : d.Λ) : (G.tateUntwist red.smooth).upperFixed F := by
  let a := fixedCoefficient red r i
  let f := clsAlg K G.σ.toRingHom
  refine ⟨Untwist.of K G.T (f a), ?_⟩
  intro u hu
  have he : G.fixedAction.act u a = a := by
    apply Subtype.ext
    exact (AlgebraAction.Equivariant.on_act G.fixed_action_equivariant u a).symm.trans
      (extremalCoeff_conjugation_upper red F d r i.property.2 hu)
  change (G.tateAction.untwist red.smooth (G.tate_factors red.smooth)).act _ _ = _
  rw [AlgebraAction.untwist_act, Untwist.val_of,
    AlgebraAction.Equivariant.on_act G.tate_action_equivariant, he]

theorem coefficient_weight (i : d.Λ) :
    (coefficientClass red r i).val ∈ d.weight (G.tateUntwist red.smooth).rep i.val := by
  let a := fixedCoefficient red r i
  let f := clsAlg K G.σ.toRingHom
  apply (d.untwist_eig G.tateAction red.smooth (G.tate_factors red.smooth) (f a) i.val).mpr
  apply (d.eig_iff G.tateAction.rep).mpr
  intro t
  rw [AlgebraAction.act_rep, AlgebraAction.Equivariant.on_act G.tate_action_equivariant,
    ← map_smul]
  apply congrArg f
  apply (show Function.Injective (Inversion.fixedIncl G.σ) from fun _ _ h => Subtype.ext h)
  have hm := extremalCoeff_conjugation_torus red F d r i.property.2 t
  rw [← ((d.mem_Λ i.val).mp i.property).1] at hm
  rw [map_smul, ← AlgebraAction.Equivariant.on_act G.fixed_action_equivariant]
  exact hm

theorem coefficient_nonzero (i : d.Λ) : (coefficientClass red r i).val ≠ 0 := by
  intro hz
  have he : cls _ (fixedCoefficient red r i) = 0 :=
    (Untwist.of K G.T).injective (hz.trans (map_zero (Untwist.of K G.T)).symm)
  obtain ⟨b,hb⟩ := (cls_eq_zero_iff _).mp he
  change b + G.σ b = extremalCoeff red F d r i.val i.property.2 at hb
  have hn : r.n⁻¹ = r.n :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using (r.manuscript red).1)
  have hc := congrArg r.n.eval hb
  rw [map_add, ← Point.inv_eval, hn, CharTwo.add_self_eq_zero,
    extremalCoeff_at_n] at hc
  exact zero_ne_one hc

theorem coefficient_one : coefficientClass red r 0 = 1 := by
  have h : fixedCoefficient red r 0 = 1 := Subtype.ext (extremalCoeff_zero red F d r)
  apply Subtype.ext
  change Untwist.of K G.T (clsAlg K G.σ.toRingHom (fixedCoefficient red r 0)) = 1
  rw [h, map_one, map_one]

theorem coefficient_mul (i j : d.Λ) :
    coefficientClass red r i * coefficientClass red r j = coefficientClass red r (i+j) := by
  have h : fixedCoefficient red r i * fixedCoefficient red r j = fixedCoefficient red r (i+j) :=
    Subtype.ext (extremalCoeff_mul red F d r i.property.2 j.property.2)
  let f := clsAlg K G.σ.toRingHom
  apply Subtype.ext
  change Untwist.of K G.T (f (fixedCoefficient red r i)) *
    Untwist.of K G.T (f (fixedCoefficient red r j)) =
      Untwist.of K G.T (f (fixedCoefficient red r (i+j)))
  rw [← map_mul, ← map_mul, h]

theorem coefficient_independent : LinearIndependent K (coefficientClass red r) := by
  rw [linearIndependent_iff']
  intro S c h i hi
  let X := G.tateUntwist red.smooth
  let f := (d.split X.rep).proj i.val ∘ₗ (X.upperFixed F).val.toLinearMap
  have he := congrArg f h
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi, map_smul] at he
  · change c i • (d.split X.rep).proj i.val (coefficientClass red r i).val = 0 at he
    rw [(d.split X.rep).proj_same (coefficient_weight red r i)] at he
    exact (smul_eq_zero.mp he).resolve_right (coefficient_nonzero red r i)
  · intro j _ hj
    rw [map_smul]
    change c j • (d.split X.rep).proj i.val (coefficientClass red r j).val = 0
    rw [(d.split X.rep).proj_other (fun h => hj (Subtype.ext h.symm))
      (coefficient_weight red r j), smul_zero]

theorem coefficient_span :
    ⊤ ≤ Submodule.span K (Set.range (coefficientClass red r)) := by
  let X := G.tateUntwist red.smooth
  obtain ⟨e⟩ := (d.schemeTheoremB red).original.tate_weights.upper
  intro x _
  rw [← e.monomial_total x]
  refine Submodule.sum_mem _ fun i _ => ?_
  let a := coefficientClass red r i
  let c := (e.equiv a).coeff i
  have he : a = e.monomial i c := by
    apply Subtype.ext
    exact ((d.split X.rep).proj_same (coefficient_weight red r i)).symm.trans (e.projected a i)
  have hc : c ≠ 0 := by
    intro hz
    apply coefficient_nonzero red r i
    change a.val = 0
    rw [he, hz, ← e.monomial_smul, zero_smul]
    rfl
  let b := (e.equiv x).coeff i
  have hm : e.monomial i b = (b / c) • a := by
    rw [he, ← e.monomial_smul, ← e.monomial_smul i c, smul_smul, div_mul_cancel₀ _ hc]
  rw [hm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

/-- The normalized monoid basis of the untwisted Tate U-invariants. -/
theorem proposition3_5_basis :
    (∃ b : Module.Basis d.Λ K ↥((G.tateUntwist red.smooth).upperFixed F),
      ∀ i, b i = coefficientClass red r i) ∧
    coefficientClass red r 0 = 1 ∧
    ∀ i j, coefficientClass red r i * coefficientClass red r j = coefficientClass red r (i+j) :=
  ⟨⟨Module.Basis.mk (coefficient_independent red r) (coefficient_span red r),
    fun i => Module.Basis.mk_apply _ _ i⟩, coefficient_one red r, coefficient_mul red r⟩

end
end PhaseTwo.Manuscript.PeterWeyl
