import PhaseTwo.HeightKernelFiltration
import PhaseTwo.HeightKernelQuotient

/-! # A good filtration in each stage and in every literal height quotient -/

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
open _root_.PhaseTwo.HeightField

/-- Two strict, exhaustive rational good filtrations. The first is on the
whole stage. The second is on its quotient by the previous stage and all
of its induced factors have highest weight of the specified height. -/
structure GoodAt (red : L.Reductive) (d : F.Data) (V : L.Representation M)
    (P Q : Submodule K M) (m : ℤ) : Prop where
  whole : ∃ I : GoodFiltrationSub d V Q, StrictStages Q I.stage ∧
    RationalSub I (L.separating_of_smooth red.smooth)
  quotient : ∃ (U : L.Representation Q) (Z : L.Representation (Piece P Q)),
    Representation.TestMap U V Q.subtype ∧ Representation.TestMap U Z (project P Q) ∧
    ∃ I : GoodFiltrationSub d Z ⊤, PureRational I (L.separating_of_smooth red.smooth) m

theorem at_level (red : L.Reductive) (J : GoodFiltrationSub d V S) (m : ℤ)
    (hp : P = S ⊓ d.W V (m-1)) (hq : Q = S ⊓ d.W V m) : GoodAt red d V P Q m := by
  subst P Q
  obtain ⟨Z,⟨U,hi,hp⟩,hr⟩ := layer_good red J m
  exact ⟨level_good red J m,⟨U,Z,hi,hp,hr⟩⟩

variable {C D : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {U : L.AlgebraAction C} {Y : L.AlgebraAction D} {f : C →ₐ[K] D}

theorem at_restriction (red : L.Reductive)
    (h : RationalRestriction d (L.separating_of_smooth red.smooth) U Y f) (m : ℤ)
    {P Q : Submodule K C}
    (hp : P = LinearMap.ker f.toLinearMap ⊓ d.W U.rep (m-1))
    (hq : Q = LinearMap.ker f.toLinearMap ⊓ d.W U.rep m) :
    GoodAt red d U.rep P Q m := by
  obtain ⟨J,_⟩ := h.kernel
  exact at_level red J m hp hq


end
end PhaseTwo.HeightKernel
