import PhaseTwo.HeightKernelRankField

/-! # Induced multiplicities on the actual quotient by the preceding height -/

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


variable [CharP K 2] [Algebra.FiniteType K A]

theorem layer_add [Module.Finite K Q] (red : L.Reductive) (hle : P ≤ Q)
    (h : Series d V ⊥ P) {X : L.Representation Q} {Y : L.Representation (Piece P Q)}
    (hi : X.TestMap V Q.subtype) (hp : X.TestMap Y (project P Q)) (μ : F.P) :
    multiplicity d V Q μ = multiplicity d V P μ + multiplicity d Y ⊤ μ := by
  let sep := L.separating_of_smooth red.smooth
  have hx := (Representation.intertwines_points sep _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr hi)
  have hy := (Representation.intertwines_points sep _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr hp)
  have hr : P ≤ LinearMap.range Q.subtype := by rwa [Submodule.range_subtype]
  have hs := h.preimage (W := X) Q.subtype Q.subtype_injective (fun g x => (hx g x).symm) hr
  have hk : LinearMap.ker (project P Q) = P.comap Q.subtype := Submodule.ker_mkQ _
  rw [← hk] at hs
  obtain ⟨J,_⟩ := hs.filtration
  have hm := multiplicity_image (V := X) (Z := V) (f := Q.subtype)
    (fun g x => (hx g x).symm) Q.subtype_injective d (LinearMap.ker (project P Q)) μ
  rw [hk,Submodule.map_comap_eq_of_le hr] at hm
  rw [← hk] at hm
  rw [← multiplicity_subtype sep hi,multiplicity_add (V := X) (Z := Y) (f := project P Q)
    (fun g x => (hy g x).symm) red (project_onto P Q) J μ,hm]

/-- Any rational realization of the inclusion and quotient yields the same counts. -/
theorem layer_multiplicity (red : L.Reductive) {sep : L.separating}
    (h : FiniteGood d V S sep) (hp : P = S ⊓ d.W V (m-1)) (hq : Q = S ⊓ d.W V m)
    {X : L.Representation Q} {Y : L.Representation (Piece P Q)}
    (hi : X.TestMap V Q.subtype) (he : X.TestMap Y (project P Q)) (μ : F.P) :
    multiplicity d Y ⊤ μ = if d.height μ = m then multiplicity d V S μ else 0 := by
  obtain ⟨J,_,hs,n,hn⟩ := h
  have ht : Module.Finite K S := hn ▸ (hs n).1
  have hf : Module.Finite K Q := by rw [hq]; exact finite_intersection ht
  let o := d.orderSectionData red
  have hP : Series d V ⊥ P := by
    rw [hp,← hn]
    exact stage_series (cut o.big (o.parameters.contracts o.positive) J (m-1)) n
  have hle : P ≤ Q := by
    rw [hp,hq]
    exact inf_le_inf_left _ (d.W_mono V (by omega))
  have ha := layer_add red hle hP hi he μ
  have hq' : multiplicity d V Q μ =
      if d.height μ ≤ m then multiplicity d V S μ else 0 := hq ▸ stage_multiplicity m μ
  have hp' : multiplicity d V P μ =
      if d.height μ ≤ m - 1 then multiplicity d V S μ else 0 := hp ▸ stage_multiplicity (m-1) μ
  rw [hp',hq'] at ha
  split_ifs at * <;> omega


end
end PhaseTwo.HeightKernel
