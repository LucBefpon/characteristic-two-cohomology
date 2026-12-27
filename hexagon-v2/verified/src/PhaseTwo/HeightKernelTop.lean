import PhaseTwo.HeightKernelCut

/-! # The top-weight slice that counts induced factors -/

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


/-- Vectors of weight μ in the maximal subrepresentation of height at most ht μ. -/
def topWeight (d : F.Data) (V : L.Representation M) (S : Submodule K M) (μ : F.P) :
    Submodule K M := (S ⊓ d.W V (d.height μ)) ⊓ d.weight V μ

def multiplicity (d : F.Data) (V : L.Representation M) (S : Submodule K M) (μ : F.P) : ℕ :=
  Module.finrank K (topWeight d V S μ)

theorem topWeight_le (h : P ≤ Q) : topWeight d V P μ ≤ topWeight d V Q μ :=
  fun _ hx => ⟨⟨h hx.1.1,hx.1.2⟩,hx.2⟩

theorem topWeight_sub : topWeight d V S μ ≤ S := fun _ hx => hx.1.1

theorem topWeight_finite [Module.Finite K S] : Module.Finite K (topWeight d V S μ) :=
  Module.Finite.of_injective (Submodule.inclusion topWeight_sub) (Submodule.inclusion_injective _)

theorem eval_zero (cell : BigCell d.weights) (con : d.ContractsBoth)
    (s : Section d V P Q α) (x : topWeight d V Q μ)
    (hx : s.atOne ⟨x.val,x.property.1.1⟩ = 0) : x.val ∈ P := by
  have hh := (d.split V).proj_highest (con.rational V).1
    x.property.1.2 (show d.height μ = _ from rfl)
  rw [(d.split V).proj_same x.property.2] at hh
  apply (s.ker ⟨x.val,x.property.1.1⟩).mp
  refine cell.oppositeCell.zero _ (fun u hu => ?_) hx
  rw [← s.act]
  exact congrArg s.q (Subtype.ext (hh.2 u hu))

theorem topWeight_other (cell : BigCell d.weights) (con : d.ContractsBoth)
    (s : Section d V P Q α) (e : μ ≠ α) : topWeight d V Q μ = topWeight d V P μ := by
  refine le_antisymm (fun x hx => ?_) (topWeight_le s.le)
  have h := s.vanishes_off e (x := ⟨x,hx.1.1⟩) hx.2
  exact ⟨⟨eval_zero cell con s ⟨x,hx⟩ h,hx.1.2⟩,hx.2⟩

def evaluation (s : Section d V P Q μ) : topWeight d V Q μ →ₗ[K] K :=
  s.atOne.comp (Submodule.inclusion topWeight_sub)

theorem evaluation_ker (cell : BigCell d.weights) (con : d.ContractsBoth)
    (s : Section d V P Q μ) :
    LinearMap.ker (evaluation s) =
      LinearMap.range (Submodule.inclusion (topWeight_le (d := d) (V := V) (μ := μ) s.le)) := by
  rw [Submodule.range_inclusion]
  apply Submodule.ext
  intro x
  constructor
  · intro hx
    exact ⟨⟨eval_zero cell con s x (LinearMap.mem_ker.mp hx),x.property.1.2⟩,x.property.2⟩
  intro hx
  apply LinearMap.mem_ker.mpr
  change (s.q ⟨x.val,x.property.1.1⟩).val 1 = 0
  rw [(s.ker _).mpr hx.1.1]
  rfl

theorem evaluation_onto (cell : BigCell d.weights) (con : d.ContractsBoth)
    (h : Series d V ⊥ P) (s : Section d V P Q μ) (hne : P ≠ Q) :
    Function.Surjective (evaluation s) := by
  have hn : ∃ z : Q, s.atOne z ≠ 0 := by
    by_contra! hz
    apply hne
    refine le_antisymm s.le fun x hx => (s.ker ⟨x,hx⟩).mp ?_
    apply Subtype.ext
    funext g
    let z : Q := ⟨V.onPoints g⁻¹ x,s.stable _ _ hx⟩
    have hh : (s.q z).val 1 = 0 := hz z
    rw [show s.q z = _ from s.act g⁻¹ ⟨x,hx⟩,inducedAct_apply,inv_inv,mul_one] at hh
    exact hh
  obtain ⟨z,hz⟩ := hn
  obtain ⟨y,hy,hw⟩ := section_lift cell con h s le_rfl z.property
  let t : Q := z - ⟨y,s.le hy⟩
  have he : s.atOne t = s.atOne z := by
    have hk : s.atOne ⟨y,s.le hy⟩ = 0 := by
      change (s.q ⟨y,s.le hy⟩).val 1 = 0
      rw [(s.ker _).mpr hy]
      rfl
    rw [show t = _ from rfl,map_sub,hk,sub_zero]
  let w := d.split V
  let x : topWeight d V Q μ :=
    ⟨w.proj μ t.val,⟨w.proj_mem (fun g _ => s.stable g) t.property μ,
      w.proj_mem (fun g _ => w.level_stable _ g) hw μ⟩,w.weight_proj _ _⟩
  have e : evaluation s x = s.atOne z := (s.eval_proj t).trans he
  intro c
  exact ⟨(c / s.atOne z) • x,by rw [map_smul,e,smul_eq_mul,div_mul_cancel₀ _ hz]⟩


end
end PhaseTwo.HeightKernel
