import PhaseTwo.GaloisLayerSource

/-! # The three Levi kernels as filtered, graded submodules -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

def Basis.restrict (b : Basis ⊤ D R)
    (e : GroundFiltration.SumData T (fun q => D q ⊓ T)) :
    Basis T (fun q => D q ⊓ T) (fun q m => T ⊓ R q m) where
  sum := e
  finite q := by
    let := b.finite q
    exact Module.Finite.of_injective
      (Submodule.inclusion (show D q ⊓ T ≤ D q from inf_le_left))
      (Submodule.inclusion_injective _)
  mono q _ _ h := inf_le_inf_left _ (b.mono q h)
  le q m := le_inf (le_trans inf_le_right (b.le q m)) inf_le_left
  negative q := by rw [b.negative,inf_bot_eq]
  exhaustive q x hx := by
    obtain ⟨m,hm⟩ := b.exhaustive q x hx.1
    exact ⟨m,hx.2,hm⟩

section
open CharTwo.AstraSprint.Levi GroundFiltration
variable {B : Type} [CharP K 2] [CommRing B] [Algebra K B] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] {G : AffineGroup K A} {L : AffineGroup K B}
    (redL : L.Reductive) (ι : L.Hom G) (red : G.Reductive)

def extKernelBasis :
    Basis (LinearMap.ker ι.pullExt.toLinearMap) (extKernel ι) (extJoint redL ι) :=
  (extBasis redL ι red).restrict (extKernelSum ι)

def barKernelBasis :
    Basis (LinearMap.ker ι.pullH.toLinearMap) (barKernel ι) (barJoint redL ι) :=
  (barBasis redL ι red).restrict (barKernelSum ι)

def tateKernelBasis (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) :
    Basis (LinearMap.ker ι.pullT.toLinearMap) (tateKernel ι red) (tateJoint redL ι red) :=
  (tateBasis redL ι red).restrict (tateKernelSum ι red redL hι)

end
end PhaseTwo.GaloisLayer
