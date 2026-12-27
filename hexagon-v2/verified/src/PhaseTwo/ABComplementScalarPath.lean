import PhaseTwo.ABComplementScalar

/-! # Cocharacter limits commute with arbitrary extensions of the ground field -/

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


variable [Algebra E R] [IsScalarTower K E R]

theorem path_scalar (ρ : (splitTorus K 1).Hom G) (x y : (G.extendField E).Point R)
    (p : (G.extendField E).Point R[X]) :
    Path (scalar E ρ) x y p ↔
      Path ρ (G.restrictPoint E R x) (G.restrictPoint E R y) (G.restrictPoint E R[X] p) := by
  constructor
  · intro h S _ _ f
    let q := f.comp (IsScalarTower.toAlgHom K E R[X])
    let : Algebra E S := q.toRingHom.toAlgebra
    let : IsScalarTower K E S := IsScalarTower.of_algebraMap_eq fun k => (q.commutes k).symm
    let g : R[X] →ₐ[E] S := { f.toRingHom with commutes' := fun _ => rfl }
    constructor
    · intro hf
      have he := congrArg (G.restrictPoint E S) ((h g).1 hf)
      rw [G.restrictPoint_natural,G.restrictPoint_natural] at he
      exact he
    intro z hf
    have he := congrArg (G.restrictPoint E S) ((h g).2 z hf)
    rw [G.restrictPoint_natural,start_scalar,G.restrictPoint_natural] at he
    exact he
  intro h S _ _ f
  let : Algebra K S := Algebra.compHom S (algebraMap K E)
  let : IsScalarTower K E S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  constructor
  · intro hf
    apply (G.restrictPoint E S).injective
    rw [G.restrictPoint_natural,G.restrictPoint_natural]
    exact (h (f.restrictScalars K)).1 hf
  intro z hf
  apply (G.restrictPoint E S).injective
  rw [G.restrictPoint_natural,start_scalar,G.restrictPoint_natural]
  exact (h (f.restrictScalars K)).2 z hf

theorem limit_scalar (ρ : (splitTorus K 1).Hom G) (x y : (G.extendField E).Point R) :
    LimitOver (scalar E ρ) x y ↔ LimitOver ρ (G.restrictPoint E R x) (G.restrictPoint E R y) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,(path_scalar E ρ _ _ _).mp hp⟩
  rintro ⟨p,hp⟩
  refine ⟨(G.restrictPoint E R[X]).symm p,(path_scalar E ρ _ _ _).mpr ?_⟩
  rwa [MulEquiv.apply_symm_apply]

theorem radical_scalar (ρ : (splitTorus K 1).Hom G) (x : (G.extendField E).Point R) :
    x ∈ radical (scalar E ρ) R ↔ G.restrictPoint E R x ∈ radical ρ R := by
  change LimitOver (scalar E ρ) x 1 ↔ LimitOver ρ _ _
  rw [limit_scalar,map_one]

theorem parabolic_scalar (ρ : (splitTorus K 1).Hom G) (x : (G.extendField E).Point R) :
    x ∈ parabolicOver (scalar E ρ) R ↔ G.restrictPoint E R x ∈ parabolicOver ρ R := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(limit_scalar E ρ _ _).mp hy⟩
  rintro ⟨y,hy⟩
  refine ⟨(G.restrictPoint E R).symm y,(limit_scalar E ρ _ _).mpr ?_⟩
  rwa [MulEquiv.apply_symm_apply]

end
end PhaseTwo.ABComplement
