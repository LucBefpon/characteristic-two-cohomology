import PhaseTwo.GroundCharacterExact
import PhaseTwo.GroundCharacterSeries
import PhaseTwo.GroundFiltrationFull
import LeviCheck.Consequences

/-! # Exactness on Levi weights over the ground field -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
open GroundFiltration
open CharTwo.AstraSprint.Levi (IsLevi)

section
variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {H : AffineGroup K A} {G : AffineGroup K B} (v : H.Hom G) {r : ℕ}

theorem along_character (τ : (splitTorus K r).Hom H) (X : G.AlgebraAction R)
    (P : Submodule K R) (hp : Module.Finite K P) :
    characterOf (v.comp τ) X P hp = characterOf τ (X.alongHom v) P hp := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro b
  have he : space (v.comp τ) X b = space τ (X.alongHom v) b := by
    apply Submodule.ext
    intro x
    rw [test,test]
    simp only [AlgebraAction.alongHom_point]
    rfl
  rw [coeff,coeff,he]

theorem along_equiv {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {e : R ≃ₐ[K] S} (h : RationalIso X Y e) :
    RationalIso (X.alongHom v) (Y.alongHom v) e := by
  constructor
  · intro D _ _ p g
    rw [AlgebraAction.alongHom_point,AlgebraAction.alongHom_point]
    exact h.forward _ _
  intro D _ _ p g
  rw [AlgebraAction.alongHom_point,AlgebraAction.alongHom_point]
  exact h.backward _ _

end

variable {K A B L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {H : AffineGroup K A} {G : AffineGroup K B} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {ι : H.Hom G}
    (redH : H.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
variable {F : (H.extendField L).Flag} {σ : (splitTorus K F.rank).Hom H.frobeniusTwist}
    (d : F.Data) (hs : Matches F σ)

section
variable {r : ℕ} (τ : (splitTorus K r).Hom H.frobeniusTwist)
    (ι : H.Hom G)

def extKernelChar (q : ℕ) : AddMonoidAlgebra ℤ (Lattice r) :=
  characterOf τ ((derived red.smooth).alongHom ι.frobeniusTwist) (extKernel ι q)
    (finite_intersection (ABDimension.finite_degree red q))

def barKernelChar (q : ℕ) : AddMonoidAlgebra ℤ (Lattice r) :=
  characterOf τ ((bar red.smooth).alongHom ι.frobeniusTwist) (barKernel ι q)
    (finite_intersection (ABDimension.bar_finite red q))

def tateKernelChar (q : ℕ) : AddMonoidAlgebra ℤ (Lattice r) :=
  characterOf τ ((tate red.smooth).alongHom ι.frobeniusTwist) (tateKernel ι red q)
    (finite_intersection (ABDimension.tate_finite red q))

end

include redH hι hs d in
theorem restriction (q : ℕ) :
    extChar red (ι.frobeniusTwist.comp σ) q = extKernelChar red σ ι q + extChar redH σ q := by
  have he : ((derived red.smooth).alongHom ι.frobeniusTwist).Equivariant
      (derived redH.smooth) ι.pullExt := by
    intro D _ _ u g
    rw [AlgebraAction.alongHom_point]
    exact derived_over ι redH.smooth red.smooth _ _
  rw [extChar,along_character]
  exact exact_char hs (GroundFiltration.along (extGeo red L) redH ι) d he
    (ext_source redH ι red d hι hs q).stable
    (LeviCheck.theoremA_levi_images_field redH red ι hι q).1
    (ABDimension.finite_degree red q) (ABDimension.finite_degree redH q)

end
end PhaseTwo.GroundCharacter
