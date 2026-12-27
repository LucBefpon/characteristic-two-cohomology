import PhaseTwo.HeightKernelStrict
import PhaseTwo.ABDegreeTransfer

/-! # The largest submodule of bounded height inherits a good filtration -/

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


theorem section_lift (cell : BigCell d.weights) (con : d.ContractsBoth)
    (h : Series d V ⊥ P) (s : Section d V P Q μ) (hm : d.height μ ≤ m) (hx : x ∈ Q) :
    ∃ y ∈ P, x - y ∈ d.W V m :=
  reduce_series cell con h ((section_relative cell con s hx).of_le le_rfl hm)

theorem section_zero (s : Section d V P Q μ) (hm : m < d.height μ)
    (hx : x ∈ Q) (hw : x ∈ d.W V m) : x ∈ P := by
  obtain ⟨f,hf⟩ := coefficient s
  apply (coefficient_kernel s hf hx).mp
  apply LinearMap.mem_ker.mpr
  funext g
  rw [Weights.Split.matrix_apply,hw g⁻¹ μ hm,map_zero]
  rfl

theorem link_cut (cell : BigCell d.weights) (con : d.ContractsBoth)
    (h : Series d V ⊥ P) (s : Link d V P Q) (m : ℤ) :
    Link d V (P ⊓ d.W V m) (Q ⊓ d.W V m) := by
  have hw : Weights.Stable V.onPoints (d.W V m) := (d.split V).level_stable m
  rcases s.2.choose_spec with he | ⟨μ,hμ,q,ho,hk,ha⟩
  · subst Q
    exact ⟨le_rfl,fun g x hx => ⟨h.stable _ _ hx.1,hw _ _ hx.2⟩,Or.inl rfl⟩
  let z : Section d V P Q μ := ⟨s.1,s.2.choose,hμ,q,ho,hk,ha⟩
  rcases le_or_gt (d.height μ) m with ht|ht
  · exact Link.intersect s hw fun _ hx => section_lift cell con h z ht hx
  refine ⟨inf_le_inf_right _ s.1,fun g x hx => ⟨z.stable _ _ hx.1,hw _ _ hx.2⟩,
    Or.inl (le_antisymm (inf_le_inf_right _ s.1) ?_)⟩
  exact fun _ hx => ⟨section_zero z ht hx.1 hx.2,hx.2⟩

def cut (cell : BigCell d.weights) (con : d.ContractsBoth)
    (J : GoodFiltrationSub d V S) (m : ℤ) : GoodFiltrationSub d V (S ⊓ d.W V m) where
  stage n := J.stage n ⊓ d.W V m
  zero := by rw [J.zero,bot_inf_eq]
  mono := fun _ _ h => inf_le_inf_right _ (J.mono h)
  le := fun n => inf_le_inf_right _ (J.le n)
  exhaustive x hx := by
    obtain ⟨i,hi⟩ := J.exhaustive x hx.1
    exact ⟨i,hi,hx.2⟩
  stable n g x hx := ⟨J.stable n g x hx.1,(d.split V).level_stable _ g x hx.2⟩
  factor n := (link_cut cell con (stage_series J n)
    ⟨J.mono (Nat.le_succ n),J.stable _,J.factor n⟩ m).2.choose_spec


end
end PhaseTwo.HeightKernel
