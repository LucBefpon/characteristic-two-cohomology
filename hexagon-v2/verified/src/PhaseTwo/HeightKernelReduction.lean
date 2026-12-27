import PhaseTwo.HeightKernelLower

/-! # Removing a single induced quotient and descending a finite filtration -/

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


theorem reduce_one (cell : BigCell d.weights) (con : d.ContractsBoth)
    (s : Section d V P Q μ) (hx : Relative d V Q m x) :
    ∃ y ∈ Q, Relative d V P m (x - y) := by
  rcases le_total (d.height μ) m with h|h
  · exact ⟨0,Q.zero_mem,by rw [sub_zero]; exact change_bound cell con s hx le_rfl h⟩
  obtain ⟨y,hy,T,ht,hxy,hk⟩ := matrix_lift (con.rational V).2 s
    (change_bound cell con s hx h le_rfl)
  have q := hx.sub (relative_mem s.stable hy)
  exact ⟨y,hy,fun g i hi => hk ⟨q g i hi,relative_mem ht hxy g i hi⟩⟩

theorem reduce_link (cell : BigCell d.weights) (con : d.ContractsBoth)
    (s : Link d V P Q) (hx : Relative d V Q m x) :
    ∃ y ∈ Q, Relative d V P m (x - y) := by
  obtain ⟨hle,hs,he | ⟨μ,hμ,q,ho,hk,ha⟩⟩ := s
  · exact ⟨0,Q.zero_mem,by rw [he,sub_zero]; exact hx⟩
  exact reduce_one cell con (μ := μ) ⟨hle,hs,hμ,q,ho,hk,ha⟩ hx

theorem reduce_series (cell : BigCell d.weights) (con : d.ContractsBoth)
    (h : Series d V ⊥ S) (hx : Relative d V S m x) :
    ∃ y ∈ S, x - y ∈ d.W V m := by
  refine series_induction (C := fun P => ∀ z, Relative d V P m z →
    ∃ y ∈ P, z - y ∈ d.W V m) h ?_ ?_ x hx
  · exact fun _ hz => ⟨0,Submodule.zero_mem _,by rw [sub_zero]; exact relative_zero.mp hz⟩
  intro P Q _ ih s z hz
  obtain ⟨a,ha,hza⟩ := reduce_link cell con s hz
  obtain ⟨b,hb,hzab⟩ := ih _ hza
  exact ⟨a+b,Q.add_mem ha (s.1 hb),by rwa [← sub_sub]⟩


end
end PhaseTwo.HeightKernel
