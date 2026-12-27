import IndBChartInduction
import IndBChartFiltration
import IndBQuotientAction

/-!
The same quotient isomorphism is rational and agrees with the geometric
identification on every base change of the literal quotient.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup Cell.Atlas
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {red : G.Reductive} {a : F.P}
  {i : N →ₗ[K] M} {V : G.Representation M} {W : Submodule K M}
local notation "sep" => G.separating_of_smooth red.smooth

namespace Factor
variable (E : Factor d red a i V)

def chartIso : (M ⧸ i.range) ≃ₗ[K] ChartSpace d red a K :=
  E.iso.trans ((charts d red).chartLinear _ _)

theorem chart_test (R : Type) [CommRing R] [Algebra K R]
    (z : (R ⊗[K] M) ⧸ (i.baseChange R).range) :
    chartExtension d red a R
        (E.chartIso.toLinearMap.baseChange R (quotientBase i R z)) =
      (charts d red).chartLinear _ _ (E.test R z) := by
  obtain ⟨x,rfl⟩ := (i.baseChange R).range.mkQ_surjective z
  rw [quotientBase_mk,←recover_test]
  change chartOver d red a R
      ((chartGround d red a).symm.toLinearMap.baseChange R
        (E.chartIso.toLinearMap.baseChange R (i.range.mkQ.baseChange R x))) =
    chartOver d red a R ((ofFactor i d red a V E).baseChange R x)
  apply congrArg (chartOver d red a R)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul r x =>
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul]
    apply congrArg (fun y : d.nabla a => r ⊗ₜ[K] y)
    change (ground d red a).symm (((charts d red).chartLinear _ _).symm
      (((charts d red).chartLinear _ _) (E.iso (i.range.mkQ x)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

theorem chart_quotient :
    ∃! Q : G.Representation (M ⧸ i.range),
      V.Intertwines Q i.range.mkQ ∧
      Q.Intertwines (chartRep d red a) E.chartIso.toLinearMap := by
  obtain ⟨Q,⟨hQ,_⟩,_⟩ := E.quotient_action
  refine ⟨Q,⟨hQ,?_⟩,?_⟩
  · apply (Representation.intertwines_points sep _ _ _).mpr
    intro g x
    obtain ⟨v,rfl⟩ := i.range.mkQ_surjective x
    rw [(Representation.intertwines_points sep _ _ _).mp hQ]
    symm
    apply (chartRep_points d red a _ _ _).mp
    exact (transport_read g _ _ (charts d red)).mpr (E.action g v)
  intro Q' hQ'
  apply Representation.equals_on_points sep
  intro g x
  obtain ⟨v,rfl⟩ := i.range.mkQ_surjective x
  rw [(Representation.intertwines_points sep _ _ _).mp hQ'.1,
    (Representation.intertwines_points sep _ _ _).mp hQ]

end Factor

/-- Applies in particular to each of the two algebras and each of the
two kernels in the manuscript theorem. The quotient action is forced. -/
theorem Series.chart_step (H : Series d red V W) (n : ℕ) (hn : H.stage n ≠ W) :
    let i := Submodule.inclusion (H.mono (Nat.le_succ n))
    ∃ a : F.P, d.Dominant a ∧
      ChartInduction d red a (Hull.incl F.minus) (d.lowerCharacter red a) ∧
      ∃ e : (H.stage (n+1) ⧸ i.range) ≃ₗ[K] ChartSpace d red a K,
        ∃! Q : G.Representation (H.stage (n+1) ⧸ i.range),
          (H.rep (n+1)).Intertwines Q i.range.mkQ ∧
            Q.Intertwines (chartRep d red a) e.toLinearMap := by
  obtain ⟨a,ha,⟨E⟩⟩ := H.factor n hn
  exact ⟨a,ha,chart_induction d red a,E.chartIso,E.chart_quotient⟩

#print axioms Factor.chart_test
#print axioms Factor.chart_quotient
#print axioms Series.chart_step
end IndB.Borel
