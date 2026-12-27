import PhaseTwo.GaloisLayerData
import PhaseTwo.GaloisFiltrationCohomology

/-! # Rational stability of the six filtered level spaces on the relative twist -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup CharTwo.Geometric CharTwo.AstraSprint.Levi
open GroundFiltration HeightKernel HeightField FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)

variable {C Z : Type} [CommRing C] [Algebra K C] [CommRing Z] [Algebra K Z]
    {X : G.AlgebraAction C} {U : G.frobeniusTwist.AlgebraAction C}
    {Y : H.AlgebraAction Z} {f : C →ₐ[K] Z} {P : Submodule K C}

omit [Algebra.FiniteType K A] in
include redH in
theorem along_stable (h : X.Over U G.relativeFrobenius (AlgHom.id K C))
    (hp : (X.alongHom ι).rep.CoeffStable P) :
    (U.alongHom ι.frobeniusTwist).rep.CoeffStable P := by
  intro v x hx
  obtain ⟨u,rfl⟩ := H.relativeFrobenius.dual_surjective
    (H.relativeFrobenius_injective redH.smooth) v
  have he := hp u x hx
  rw [AlgebraAction.alongHom_action] at he
  rw [AlgebraAction.alongHom_action,dual_square,dual_action h]
  exact he

omit [Algebra.FiniteType K A] in
include redH in
theorem joint_stable (h : X.Over U G.relativeFrobenius (AlgHom.id K C))
    (hf : Y.Over X ι f) (hp : (X.alongHom ι).rep.CoeffStable P) :
    (U.alongHom ι.frobeniusTwist).rep.CoeffStable (LinearMap.ker f.toLinearMap ⊓ P) := by
  apply along_stable redH ι h
  intro u x hx
  refine ⟨?_,hp u _ hx.2⟩
  change f ((X.alongHom ι).rep.action u x) = 0
  rw [AlgebraAction.alongHom_action,← AlgebraAction.over_action.mp hf]
  rw [show f x = 0 from hx.1,map_zero]

theorem ext_stable (q : ℕ) (m : ℤ) :
    ((derived red.smooth).alongHom ι.frobeniusTwist).rep.CoeffStable (extPart redH ι q m) :=
  along_stable redH ι (derived_factor (G := G) red.smooth) (extPart_stable redH ι red q m)

theorem bar_stable (q : ℕ) (m : ℤ) :
    ((bar red.smooth).alongHom ι.frobeniusTwist).rep.CoeffStable (barPart redH ι q m) :=
  along_stable redH ι (bar_factor (G := G) red.smooth) (barPart_stable redH ι red q m)

theorem tate_stable (q : ℕ) (m : ℤ) :
    ((tate red.smooth).alongHom ι.frobeniusTwist).rep.CoeffStable (tatePart redH ι red q m) :=
  along_stable redH ι (tate_factor (G := G) red.smooth) (tatePart_stable redH ι red q m)

theorem ext_kernel_stable (q : ℕ) (m : ℤ) :
    ((derived red.smooth).alongHom ι.frobeniusTwist).rep.CoeffStable (extJoint redH ι q m) :=
  joint_stable redH ι (derived_factor (G := G) red.smooth) ι.ext_over (extPart_stable redH ι red q m)

theorem bar_kernel_stable (q : ℕ) (m : ℤ) :
    ((bar red.smooth).alongHom ι.frobeniusTwist).rep.CoeffStable (barJoint redH ι q m) :=
  joint_stable redH ι (bar_factor (G := G) red.smooth) ι.cup_over (barPart_stable redH ι red q m)

theorem tate_kernel_stable (q : ℕ) (m : ℤ) :
    ((tate red.smooth).alongHom ι.frobeniusTwist).rep.CoeffStable (tateJoint redH ι red q m) :=
  joint_stable redH ι (tate_factor (G := G) red.smooth) ι.tate_over (tatePart_stable redH ι red q m)

end PhaseTwo.GaloisLayer
