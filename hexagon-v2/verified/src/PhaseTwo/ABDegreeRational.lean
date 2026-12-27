import PhaseTwo.ABDegreeFinite

/-! # Rational good filtrations of finite-dimensional direct summands -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AffineGroup.Flag
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


/-- An actual finite filtration by rational induced sections. Stages
are strictly increasing until the stated subspace has been reached. -/
def FiniteGood (d : F.Data) (V : L.Representation M) (S : Submodule K M) (sep : L.separating) :
    Prop :=
  ∃ J : GoodFiltrationSub d V S, RationalSub J sep ∧ StrictStages S J.stage ∧ ∃ n, J.stage n = S

variable [CharP K 2] [Algebra.FiniteType K A]

theorem Series.finiteGood (red : L.Reductive) (h : Series d V ⊥ S) :
    FiniteGood d V S (L.separating_of_smooth red.smooth) := by
  obtain ⟨J,n,hn⟩ := h.filtration
  obtain ⟨I,hi,he⟩ := strict_sub red J
  obtain ⟨m,hm⟩ := he n
  exact ⟨I,rational_sub _ _,hi,m,hm.trans hn⟩

/-- Finite-dimensional direct summands of a possibly infinite good
filtration inherit a finite good filtration, with no compatibility
between the projector and the filtration assumed. -/
theorem Retracts.finite_series (red : L.Reductive) {e : M →ₗ[K] M}
    (r : Retracts V e S U) [Module.Finite K S]
    (J : GoodFiltrationSub d V U) : Series d V ⊥ S := by
  obtain ⟨I,hi,_⟩ := strict_sub red J
  obtain ⟨n,hn⟩ := common_stage I r.le
  have hf : Module.Finite K (I.stage n) := (hi n).1
  have r' : Retracts V e S (I.stage n) :=
    ⟨hn,fun x hx => r.mem x (I.le n hx),r.fixes,r.idem,r.act⟩
  let q := d.orderSectionData red
  exact r'.series (stage_series I n) q.big (q.parameters.contracts q.positive)

theorem Retracts.finiteGood (red : L.Reductive) {e : M →ₗ[K] M}
    (r : Retracts V e S U) [Module.Finite K S]
    (J : GoodFiltrationSub d V U) :
    FiniteGood d V S (L.separating_of_smooth red.smooth) :=
  (r.finite_series red J).finiteGood red


end
end PhaseTwo.ABDegree
