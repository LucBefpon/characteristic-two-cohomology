import PhaseTwo.HeightKernelTop

/-! # Intrinsic multiplicities count the actual proper steps of every good filtration -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}


open scoped Classical

omit [IsAlgClosed K] in
theorem rank_short {D : Type} [AddCommGroup D] [Module K D] [Module.Finite K M]
    {i : D →ₗ[K] M} {p : M →ₗ[K] N} (hi : Function.Injective i)
    (hk : LinearMap.ker p = LinearMap.range i) (hp : Function.Surjective p) :
    Module.finrank K M = Module.finrank K D + Module.finrank K N := by
  have he := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp,finrank_top,hk,← (LinearEquiv.ofInjective i hi).finrank_eq,
    add_comm] at he
  exact he.symm

theorem count_section [Module.Finite K Q] (cell : BigCell d.weights) (con : d.ContractsBoth)
    (h : Series d V ⊥ P) (s : Section d V P Q μ) (hne : P ≠ Q) :
    multiplicity d V Q μ = multiplicity d V P μ + 1 := by
  let := topWeight_finite (d := d) (V := V) (S := Q) (μ := μ)
  simpa only [multiplicity,Module.finrank_self] using rank_short (Submodule.inclusion_injective _)
    (evaluation_ker cell con s) (evaluation_onto cell con h s hne)

/-- A proper step with an induced quotient of the specified highest weight.
Repetitions, including the tail of a finite filtration, contribute zero. -/
def HasFactor (d : F.Data) (V : L.Representation M) (μ : F.P)
    (P Q : Submodule K M) : Prop := P ≠ Q ∧ Nonempty (Section d V P Q μ)

theorem count_link [Module.Finite K Q] (cell : BigCell d.weights) (con : d.ContractsBoth)
    (h : Series d V ⊥ P) (s : Link d V P Q) (μ : F.P) :
    multiplicity d V Q μ =
      multiplicity d V P μ + if HasFactor d V μ P Q then 1 else 0 := by
  split
  · next hs =>
      obtain ⟨hne,⟨z⟩⟩ := hs
      exact count_section cell con h z hne
  next hn =>
    rw [add_zero]
    rcases s.2.choose_spec with he | ⟨α,ha,q,ho,hk,he⟩
    · rw [he]
    let z : Section d V P Q α := ⟨s.1,s.2.choose,ha,q,ho,hk,he⟩
    by_cases e : μ = α
    · by_cases eq : P = Q
      · rw [eq]
      exact (hn ⟨eq,⟨e.symm ▸ z⟩⟩).elim
    rw [multiplicity,topWeight_other cell con z e]
    rfl

def factorCount (J : GoodFiltrationSub d V S) (μ : F.P) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => HasFactor d V μ (J.stage i) (J.stage (i+1))).card

theorem factorCount_succ (J : GoodFiltrationSub d V S) (μ : F.P) (n : ℕ) :
    factorCount J μ (n+1) = factorCount J μ n +
      if HasFactor d V μ (J.stage n) (J.stage (n+1)) then 1 else 0 := by
  by_cases h : HasFactor d V μ (J.stage n) (J.stage (n+1)) <;>
    simp [factorCount,Finset.range_add_one,Finset.filter_insert,h]

variable [CharP K 2] [Algebra.FiniteType K A]

theorem count_prefix (red : L.Reductive) (J : GoodFiltrationSub d V S) (μ : F.P) (n : ℕ) :
    factorCount J μ n = multiplicity d V (J.stage n) μ := by
  let o := d.orderSectionData red
  have hs (i : ℕ) : Link d V (J.stage i) (J.stage (i+1)) :=
    ⟨J.mono (Nat.le_succ i),J.stable _,J.factor _⟩
  induction n with
  | zero =>
    rw [J.zero,multiplicity,topWeight,bot_inf_eq,bot_inf_eq]
    simp [factorCount]
  | succ n ih =>
    let := LeviCheck.finite_stage red d _ _ J.zero hs (n+1)
    rw [factorCount_succ,ih,count_link o.big (o.parameters.contracts o.positive)
      (stage_series J n) (hs n)]

theorem count_factors (red : L.Reductive) (J : GoodFiltrationSub d V S) (μ : F.P)
    {n : ℕ} (hn : J.stage n = S) : factorCount J μ n = multiplicity d V S μ := by
  rw [count_prefix red,hn]


end
end PhaseTwo.HeightKernel
