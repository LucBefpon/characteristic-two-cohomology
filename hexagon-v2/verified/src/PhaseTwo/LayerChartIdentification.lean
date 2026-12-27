import PhaseTwo.LayerChartLabels
import PhaseTwo.GaloisLayerFull

/-! # Comparing the actual subspaces and partial sums that define the filtrations -/

namespace PhaseTwo.LayerChart
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField Isotypic IsotypicStar GaloisLayer FrobeniusAction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {P Q : Submodule K M}
    {a b : Decomposition V P Q}

structure Identification (a b : Decomposition V P Q) where
  e : b.I ≃ a.I
  space : ∀ i, a.space (e i) = b.space i

namespace Identification
variable (p : Identification a b)

def symm : Identification b a where
  e := p.e.symm
  space i := by rw [← p.space,p.e.apply_symm_apply]

theorem unique (q : Identification a b) : p.e = q.e :=
  Equiv.ext fun i => a.indep.injective a.nonzero ((p.space i).trans (q.space i).symm)

def trans {c : Decomposition V P Q} (q : Identification b c) : Identification a c where
  e := q.e.trans p.e
  space i := (p.space _).trans (q.space i)

theorem part (S : Finset b.I) :
    a.partSum (S.map p.e.toEmbedding) = b.partSum S := by
  unfold Decomposition.partSum
  induction S using Finset.induction_on with
  | empty => rw [Finset.map_empty,Finset.sup_empty,Finset.sup_empty]
  | insert i S _ ih =>
    rw [Finset.map_insert,Finset.sup_insert,Finset.sup_insert,ih]
    exact congrArg (· ⊔ _) (p.space i)

theorem cut (S : Finset b.I) :
    a.cut (S.map p.e.toEmbedding) = b.cut S := by
  ext x
  change (∃ hx : x ∈ Q, HeightKernel.project P Q ⟨x,hx⟩ ∈ a.partSum _) ↔
    ∃ hx : x ∈ Q, HeightKernel.project P Q ⟨x,hx⟩ ∈ b.partSum S
  rw [p.part]

theorem factor {D U : Submodule K M} {i : b.I}
    (h : Nonempty (GaloisFiltration.Factor V b.pair.layer D U (b.space i))) :
    Nonempty (GaloisFiltration.Factor V a.pair.layer D U (a.space (p.e i))) := by
  rw [p.space]
  obtain ⟨f⟩ := h
  exact ⟨⟨f.le,f.stable,f.map,f.onto,f.ker,
    fun u x => (f.act u x).trans (LayerSplit.pair_action b.pair a.pair u _)⟩⟩

end Identification
end
end PhaseTwo.LayerChart
