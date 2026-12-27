import PhaseTwo.ABComplementScalarPath

/-! # Field extension of a scheme complement -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}
variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}
variable (E : Type) [Field E] [Algebra K E]


theorem fixed_scalar [Algebra E R] [IsScalarTower K E R] (ρ : (splitTorus K 1).Hom G)
    (x : (G.extendField E).Point R) :
    ABReview.Centralizes (scalar E ρ) x ↔ ABReview.Centralizes ρ (G.restrictPoint E R x) :=
  ⟨fun h => ((limit_scalar E ρ x x).mp (constant_limit h)).fixed,
   fun h => ((limit_scalar E ρ x x).mpr (constant_limit h)).fixed⟩

theorem factors_scalar [Algebra E R] [IsScalarTower K E R] :
    Factors (scalar E ρ) (ι.scalarExtension E) R ↔ Factors ρ ι R := by
  have hr (m : (L.extendField E).Point R) :
      (ι.scalarExtension E).point m ∈ parabolicOver (scalar E ρ) R ↔
        ι.point (L.restrictPoint E R m) ∈ parabolicOver ρ R := by
    rw [parabolic_scalar,ι.scalarExtension_point E]
  have hl (m : (L.extendField E).Point R) (w : (G.extendField E).Point R) :
      LimitOver (scalar E ρ) ((ι.scalarExtension E).point m) w ↔
        LimitOver ρ (ι.point (L.restrictPoint E R m)) (G.restrictPoint E R w) := by
    rw [limit_scalar,ι.scalarExtension_point E]
  constructor
  · intro h
    apply factors_iff.mpr
    constructor
    · intro m
      obtain ⟨p,rfl⟩ := (L.restrictPoint E R).surjective m
      exact (hr p).mp (h.range p)
    intro w hw
    obtain ⟨y,rfl⟩ := (G.restrictPoint E R).surjective w
    obtain ⟨m,hm⟩ := h.lift ((fixed_scalar E ρ _).mpr hw)
    refine ⟨_,(hl m y).mp hm,fun n hn => ?_⟩
    obtain ⟨p,rfl⟩ := (L.restrictPoint E R).surjective n
    exact congrArg (L.restrictPoint E R) (h.unique ((hl p y).mpr hn) hm)
  intro h
  apply factors_iff.mpr
  refine ⟨fun p => (hr p).mpr (h.range _),?_⟩
  intro w hw
  obtain ⟨m,hm⟩ := h.lift ((fixed_scalar E ρ _).mp hw)
  obtain ⟨p,rfl⟩ := (L.restrictPoint E R).surjective m
  exact ⟨p,(hl p w).mpr hm,fun n hn =>
    (L.restrictPoint E R).injective (h.unique ((hl n w).mp hn) hm)⟩

theorem SchemeComplement.scalarExtension (h : SchemeComplement ρ ι) :
    SchemeComplement (scalar E ρ) (ι.scalarExtension E) := by
  intro R _ _
  let : Algebra K R := Algebra.compHom R (algebraMap K E)
  let : IsScalarTower K E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (factors_scalar E).mpr (h R)

end
end PhaseTwo.ABComplement
