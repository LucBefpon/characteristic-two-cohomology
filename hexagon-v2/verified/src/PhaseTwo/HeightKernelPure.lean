import PhaseTwo.HeightKernelImage

/-! # A filtration of the layer by modules of exactly the prescribed height -/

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

def Pure (d : F.Data) (Z : L.Representation N) (m : ℤ) (P Q : Submodule K N) : Prop :=
  P = Q ∨ ∃ μ, d.height μ = m ∧ Nonempty (Section d Z P Q μ)

namespace LayerMap
variable (u : LayerMap d V S m Z)

theorem pure_step (cell : BigCell d.weights) (con : d.ContractsBoth) (hq : Q ≤ S)
    (h : Series d V ⊥ P) (s : Link d V P Q) :
    Pure d Z m (u.image P) (u.image Q) := by
  rcases s.2.choose_spec with he|⟨μ,hμ,q,ho,hk,ha⟩
  · exact Or.inl (congrArg u.image he)
  let z : Section d V P Q μ := ⟨s.1,s.2.choose,hμ,q,ho,hk,ha⟩
  rcases lt_trichotomy (d.height μ) m with hl|he|hg
  · refine Or.inl (le_antisymm (u.le s.1) ?_)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,ht⟩ := section_lift cell con h z (show d.height μ ≤ m - 1 by omega) hx.1
    have hw := d.W_mono V (show m - 1 ≤ m by omega) ht
    have hsub : x-y ∈ S ⊓ d.W V m := ⟨hq (Q.sub_mem hx.1 (s.1 hy)),hw⟩
    have hzero := (u.vanishes _ hsub).mpr ht
    rw [map_sub,sub_eq_zero] at hzero
    refine ⟨y,⟨hy,?_⟩,hzero.symm⟩
    have hyw := (d.W V m).sub_mem hx.2 hw
    rw [sub_sub_cancel] at hyw
    exact hyw
  · exact Or.inr ⟨μ,he,u.keep cell con hq h z he⟩
  refine Or.inl (le_antisymm (u.le s.1) ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨section_zero z hg hx.1 hx.2,hx.2⟩,rfl⟩

theorem steps (cell : BigCell d.weights) (con : d.ContractsBoth)
    (J : GoodFiltrationSub d V S) (n : ℕ) :
    Pure d Z m (u.image (J.stage n)) (u.image (J.stage (n+1))) :=
  u.pure_step cell con (J.le _) (stage_series J n) ⟨J.mono (Nat.le_succ n),J.stable _,J.factor n⟩

def filtration (cell : BigCell d.weights) (con : d.ContractsBoth)
    (J : GoodFiltrationSub d V S) : GoodFiltrationSub d Z ⊤ where
  stage n := u.image (J.stage n)
  zero := by rw [J.zero,image,bot_inf_eq,Submodule.map_bot]
  mono := fun _ _ h => u.le (J.mono h)
  le := fun _ => le_top
  exhaustive y _ := by
    obtain ⟨x,hx,rfl⟩ := u.onto y
    obtain ⟨n,hn⟩ := J.exhaustive _ hx.1
    exact ⟨n,x,⟨hn,hx.2⟩,rfl⟩
  stable n := u.stable (J.le _) (J.stable _)
  factor n := by
    rcases u.steps cell con J n with he | ⟨μ,_,⟨s⟩⟩
    · exact Or.inl he
    exact s.link.2.choose_spec
end LayerMap


end
end PhaseTwo.HeightKernel
