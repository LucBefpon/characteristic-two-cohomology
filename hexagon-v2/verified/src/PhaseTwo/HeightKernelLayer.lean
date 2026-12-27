import PhaseTwo.HeightKernelCut

/-! # The literal height subquotient and its rational action -/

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


/-- The height layer of `S`, formed inside its ambient rational representation. -/
abbrev Layer (d : F.Data) (V : L.Representation M) (S : Submodule K M) (m : ℤ) :=
  ↥(S ⊓ d.W V m) ⧸ ((S ⊓ d.W V (m-1)).comap (S ⊓ d.W V m).subtype)

/-- A linear extension of the quotient map, used only on the upper level. -/
structure LayerMap (d : F.Data) (V : L.Representation M) (S : Submodule K M)
    (m : ℤ) (Z : L.Representation N) where
  p : M →ₗ[K] N
  act : ∀ (g : L.Point K) (x : M), x ∈ S ⊓ d.W V m → p (V.onPoints g x) = Z.onPoints g (p x)
  vanishes : ∀ x ∈ S ⊓ d.W V m, p x = 0 ↔ x ∈ d.W V (m-1)
  onto : ∀ y, ∃ x ∈ S ⊓ d.W V m, p x = y

/-- Both arrows exhibit the given quotient action on every test algebra. -/
def IsLayer (d : F.Data) (V : L.Representation M) (S : Submodule K M) (m : ℤ)
    (Z : L.Representation (Layer d V S m)) : Prop :=
  ∃ U : L.Representation (S ⊓ d.W V m : Submodule K M),
    Representation.TestMap U V (S ⊓ d.W V m).subtype ∧
    Representation.TestMap U Z ((S ⊓ d.W V (m-1)).comap (S ⊓ d.W V m).subtype).mkQ

theorem layer_exists (sep : L.separating) (hs : Weights.Stable V.onPoints S)
    (d : F.Data) (m : ℤ) :
    ∃ Z : L.Representation (Layer d V S m), IsLayer d V S m Z ∧
      Nonempty (LayerMap d V S m Z) := by
  let P := S ⊓ d.W V m
  let Q := (S ⊓ d.W V (m-1)).comap P.subtype
  have hp : Weights.Stable V.onPoints P := fun g x hx =>
    ⟨hs g x hx.1,(d.split V).level_stable m g x hx.2⟩
  obtain ⟨U,_,hu,hup⟩ := Representation.stable_rep sep hp
  have hq : Weights.Stable U.onPoints Q := by
    intro g x hx
    change (U.onPoints g x).val ∈ S ⊓ d.W V (m-1)
    rw [hup]
    exact ⟨hs g _ x.property.1,(d.split V).level_stable _ g _ hx.2⟩
  obtain ⟨Z,hz⟩ := U.quotient_rep Q (fun u _ hx =>
    Representation.stable_of_points sep U Q hq hx u)
  have hzp := (Representation.intertwines_points sep U Z Q.mkQ).mp hz
  obtain ⟨p,he⟩ := Q.mkQ.exists_extend
  have h (x : P) : p x.val = Q.mkQ x := LinearMap.congr_fun he x
  refine ⟨Z,⟨U,hu,(Representation.intertwines_test _ _ _).mp hz⟩,⟨⟨p,?_,?_,?_⟩⟩⟩
  · intro g x hx
    exact (congrArg p (hup g ⟨x,hx⟩).symm).trans ((h _).trans
      ((hzp g ⟨x,hx⟩).symm.trans (congrArg (Z.onPoints g) (h ⟨x,hx⟩).symm)))
  · intro x hx
    rw [show p x = Q.mkQ ⟨x,hx⟩ from h ⟨x,hx⟩]
    exact (Submodule.Quotient.mk_eq_zero Q).trans ⟨fun h => h.2,fun h => ⟨hx.1,h⟩⟩
  intro y
  obtain ⟨x,rfl⟩ := Q.mkQ_surjective y
  exact ⟨x.val,x.property,h x⟩


end
end PhaseTwo.HeightKernel
