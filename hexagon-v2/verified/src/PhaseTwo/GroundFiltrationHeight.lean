import PhaseTwo.GroundFiltrationPure
import PhaseTwo.HeightKernelCounted
import PhaseTwo.HeightKernelPair

/-! # The intrinsic height quotient of a finite good module is pure -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.ExtensionA204.OrbitAndOrdinary LeviCheck
open _root_.PhaseTwo.ABDegree _root_.PhaseTwo.HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {L A N : Type} [Field L] [CharP L 2] [CommRing A] [Algebra L A]
    [Algebra.FiniteType L A] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {G : AffineGroup L A} {Z : G.Representation N} {F : G.Flag} {d : F.Data}
    {m : ℤ}


variable {P Q S : Submodule L N}

theorem pure_piece (red : G.Reductive) (hp : P = S ⊓ d.W Z (m-1)) (hq : Q = S ⊓ d.W Z m)
    (h : FiniteGood d Z S (G.separating_of_smooth red.smooth)) (b : Pair Z P Q)
    (hj : Nonempty (GoodFiltrationSub d b.layer ⊤)) : PureLayer d b.layer m := by
  have hh := h
  obtain ⟨J,_,hs,n,hn⟩ := hh
  have ht : Module.Finite L S := hn ▸ (hs n).1
  have hf : Module.Finite L Q := by rw [hq]; exact finite_intersection ht
  let o := d.orderSectionData red
  have hP : Series d Z ⊥ P := by
    rw [hp,← hn]
    exact stage_series (cut o.big (o.parameters.contracts o.positive) J (m-1)) n
  have he (g : G.Point L) (x : Q) :
      Q.subtype (b.level.onPoints g x) = Z.onPoints g (Q.subtype x) :=
    b.act_level _ x
  have hr : P ≤ LinearMap.range Q.subtype := by
    rw [Submodule.range_subtype,hp,hq]
    exact inf_le_inf_left _ (d.W_mono Z (by omega))
  have hk := hP.preimage Q.subtype Q.subtype_injective he hr
  have hk' : LinearMap.ker (HeightKernel.project P Q) = P.comap Q.subtype := Submodule.ker_mkQ _
  rw [← hk'] at hk
  obtain ⟨I,_⟩ := hk.filtration
  have ha (i : ℤ) := strict_surjective (V := b.level) (Z := b.layer)
    (f := HeightKernel.project P Q) red (fun g x => (b.act_project _ x).symm) (project_onto P Q) I i
  refine ⟨inferInstance,hj,?_,?_⟩
  · have hu : d.W b.level m = ⊤ := by
      rw [reflect_level he Q.subtype_injective]
      exact top_unique fun x _ => (hq.le x.property).2
    rw [← ha,hu,Submodule.map_top,LinearMap.range_eq_top.mpr (project_onto _ _)]
  rw [← ha,reflect_level he Q.subtype_injective]
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (project_zero x).mpr (hp.ge ⟨(hq.le x.property).1,hx⟩)

theorem quotient_data (red : G.Reductive) (hp : P = S ⊓ d.W Z (m-1)) (hq : Q = S ⊓ d.W Z m)
    (h : FiniteGood d Z S (G.separating_of_smooth red.smooth)) :
    ∃ b : Pair Z P Q, PureLayer d b.layer m ∧
      ∀ μ, HeightKernel.multiplicity d b.layer ⊤ μ =
        if d.height μ = m then HeightKernel.multiplicity d Z S μ else 0 := by
  have ha := counted_at red hp hq (fun μ => rfl) h
  obtain ⟨X,Y,hx,hy,J,_⟩ := ha.toGoodAt.quotient
  let b : Pair Z P Q := ⟨X,Y,(Representation.intertwines_test _ _ _).mpr hx,
    (Representation.intertwines_test _ _ _).mpr hy⟩
  exact ⟨b,pure_piece red hp hq h b ⟨J⟩,layer_multiplicity red h hp hq hx hy⟩

end
end PhaseTwo.GroundFiltration
