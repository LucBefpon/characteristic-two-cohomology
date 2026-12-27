import PhaseTwo.HeightKernelCoefficient

/-! # A height bound on translates modulo a subrepresentation -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}


/-- The orbit of x has heights at most m modulo S. -/
def Relative (d : F.Data) (V : L.Representation M) (S : Submodule K M) (m : ℤ) (x : M) : Prop :=
  ∀ (g : L.Point K) (α : F.P), m < d.height α → (d.split V).proj α (V.onPoints g x) ∈ S

theorem relative_zero : Relative d V ⊥ m x ↔ x ∈ d.W V m :=
  ⟨fun h g i hi => (Submodule.mem_bot K).mp (h g i hi),
    fun h g i hi => (Submodule.mem_bot K).mpr (h g i hi)⟩

theorem Relative.of_le (hx : Relative d V S m x) (hst : S ≤ T) {n : ℤ} (hle : m ≤ n) :
    Relative d V T n x := fun g i hi => hst (hx g i (hle.trans_lt hi))

theorem Relative.sub (hx : Relative d V S m x) (hy : Relative d V S m y) :
    Relative d V S m (x - y) := by
  intro g i hi
  rw [map_sub,map_sub]
  exact S.sub_mem (hx g i hi) (hy g i hi)

theorem relative_mem (hs : Weights.Stable V.onPoints S) (hx : x ∈ S) :
    Relative d V S m x :=
  fun g α _ => (d.split V).proj_mem (fun t _ => hs t) (hs g _ hx) α

theorem change_bound (cell : BigCell d.weights) (con : d.ContractsBoth)
    (s : Section d V P Q μ) (hx : Relative d V Q m x) {n : ℤ}
    (hm : m ≤ n) (hμ : d.height μ ≤ n) : Relative d V P n x :=
  fun g α hα => high_weight_zero cell con s
    (z := ⟨_,hx g α (hm.trans_lt hα)⟩) ((d.split V).weight_proj _ _) (hμ.trans_lt hα)

theorem section_relative (cell : BigCell d.weights) (con : d.ContractsBoth)
    (s : Section d V P Q μ) (hx : x ∈ Q) : Relative d V P (d.height μ) x :=
  change_bound cell con s (relative_mem s.stable hx) le_rfl le_rfl

theorem coefficient_kernel (s : Section d V P Q μ) {f : M →ₗ[K] K}
    (hf : ∀ z : Q, (d.split V).matrix f μ z.val = (s.q z).val)
    (hx : x ∈ Q) : x ∈ LinearMap.ker ((d.split V).matrix f μ) ↔ x ∈ P := by
  rw [LinearMap.mem_ker,hf ⟨x,hx⟩,← s.ker ⟨x,hx⟩]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩


end
end PhaseTwo.HeightKernel
