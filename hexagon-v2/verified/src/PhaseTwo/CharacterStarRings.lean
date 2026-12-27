import PhaseTwo.CharacterStarCohomology
import PhaseTwo.CharacterStarTransport
import PhaseTwo.HeightKernelAscent

/-! # Comparison of characters on the three rings and their restriction kernels -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct Classical
open IsotypicStar FrobeniusAction HeightField HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 780000
open GroundCharacter GroundFiltration
open CharTwo.AstraSprint.Levi (IsLevi)
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {H : AffineGroup K A} {G : AffineGroup K B} (redH : H.Reductive) (ι : H.Hom G)
    (red : G.Reductive)
variable {E D : Type} [Field E] [Algebra K E] [CharP E 2] [Field D] [Algebra K D]
    [CharP D 2] {m n : ℕ}
    {ρ : (splitTorus E n).Hom (H.extendField E).frobeniusTwist}
    {τ : (splitTorus D m).Hom (H.extendField D).frobeniusTwist}
    {u : Lattice m ≃ₗ[ℤ] Lattice n}

structure Rings (redH : H.Reductive) (ρ : (splitTorus E n).Hom (H.extendField E).frobeniusTwist)
    (τ : (splitTorus D m).Hom (H.extendField D).frobeniusTwist)
    (u : Lattice m ≃ₗ[ℤ] Lattice n) : Prop where
  ext : Transports u (extChar (redH.extendField D) τ) (extChar (redH.extendField E) ρ)
  bar : Transports u (barChar (redH.extendField D) τ) (barChar (redH.extendField E) ρ)
  tate : Transports u (tateChar (redH.extendField D) τ) (tateChar (redH.extendField E) ρ)

omit [CharP K 2] in
theorem Rings.of_ext
    (h : Transports u (extChar (redH.extendField D) τ) (extChar (redH.extendField E) ρ)) :
    Rings redH ρ τ u :=
  ⟨h,h.congr (bar_eq _ _) (bar_eq _ _),h.congr (tate_eq _ _) (tate_eq _ _)⟩

structure Restriction (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (ρ : (splitTorus E n).Hom (H.extendField E).frobeniusTwist)
    (τ : (splitTorus D m).Hom (H.extendField D).frobeniusTwist)
    (u : Lattice m ≃ₗ[ℤ] Lattice n) : Prop where
  target : Rings redH ρ τ u
  ambient : Rings red ((ι.scalarExtension E).frobeniusTwist.comp ρ)
    ((ι.scalarExtension D).frobeniusTwist.comp τ) u
  ext : Transports u (extKernelChar (red.extendField D) τ (ι.scalarExtension D))
    (extKernelChar (red.extendField E) ρ (ι.scalarExtension E))
  bar : Transports u (barKernelChar (red.extendField D) τ (ι.scalarExtension D))
    (barKernelChar (red.extendField E) ρ (ι.scalarExtension E))
  tate : Transports u (tateKernelChar (red.extendField D) τ (ι.scalarExtension D))
    (tateKernelChar (red.extendField E) ρ (ι.scalarExtension E))

theorem Restriction.of_ext (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (a : Rings redH ρ τ u)
    (b : Rings red ((ι.scalarExtension E).frobeniusTwist.comp ρ)
      ((ι.scalarExtension D).frobeniusTwist.comp τ) u)
    (h : Transports u (extKernelChar (red.extendField D) τ (ι.scalarExtension D))
      (extKernelChar (red.extendField E) ρ (ι.scalarExtension E))) :
    Restriction redH ι red ρ τ u :=
  ⟨a,b,h,h.congr (bar_kernel_eq _ _ _) (bar_kernel_eq _ _ _),
    h.congr (tate_kernel_eq (redH.extendField D) (red.extendField D) (levi_tower redH red hι D) _)
      (tate_kernel_eq (redH.extendField E) (red.extendField E) (levi_tower redH red hι E) _)⟩

end
end PhaseTwo.CharacterStar
