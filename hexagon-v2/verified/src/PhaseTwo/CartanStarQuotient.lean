import PhaseTwo.CartanStarAbsolute

/-! # The quotient of the dominant Cartan labels by the geometric star action -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable [CharP E 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (u : WeightBlock.Chart X J P d) (red : G.Reductive)
    {ρ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

section
omit [CharP E 2]

def orbitRelation (d : F.Data) : Setoid d.Λ where
  r i j := ∃ σ : L ≃ₐ[K] L, based red F σ i.val = j.val
  iseqv := by
    constructor
    · exact fun i => ⟨1,based_one red F i.val⟩
    · rintro i j ⟨σ,h⟩
      exact ⟨σ⁻¹,by rw [← h,← based_mul,inv_mul_cancel,based_one]⟩
    rintro i j k ⟨σ,h⟩ ⟨τ,e⟩
    exact ⟨τ*σ,by rw [based_mul,h,e]⟩

abbrev Orbits (d : F.Data) := Quotient (orbitRelation red d)

def orbitOf (d : F.Data) (i : d.Λ) : Orbits red d := Quotient.mk (orbitRelation red d) i

theorem orbitOf_iff (i j : d.Λ) : orbitOf red d i = orbitOf red d j ↔
    ∃ σ : L ≃ₐ[K] L, based red F σ i.val = j.val :=
  ⟨Quotient.exact,@Quotient.sound _ (orbitRelation red d) i j⟩

theorem orbitOf_onto (d : F.Data) : Function.Surjective (orbitOf red d) :=
  Quotient.exists_rep
end

section
variable [FiniteDimensional K E] [Normal K E] [Normal K L]
def orbitIndex : Orbits red d ≃ (u.system red hs).Index :=
  let f : Orbits red d → (u.system red hs).Index := Quotient.lift
    (u.system red hs).index (fun i j h => (index_iff u red hs i j).mpr h)
  Equiv.ofBijective f (by
    constructor
    · intro x y h
      obtain ⟨i,rfl⟩ := orbitOf_onto red d x
      obtain ⟨j,rfl⟩ := orbitOf_onto red d y
      exact (orbitOf_iff red i j).mpr ((index_iff u red hs i j).mp h)
    intro a
    obtain ⟨i,rfl⟩ := (u.system red hs).index_onto a
    exact ⟨orbitOf red d i,rfl⟩)

theorem orbitIndex_apply (i : d.Λ) :
    orbitIndex u red hs (orbitOf red d i) = (u.system red hs).index i := rfl

end
variable [FiniteDimensional K E] [IsGalois K E] [Normal K L]

def orbitLabel : Orbits red d ≃ WeightBlock.Label X J :=
  (orbitIndex u red hs).trans (u.labels red hs)

theorem orbitLabel_apply (i : d.Λ) :
    orbitLabel u red hs (orbitOf red d i) = u.labels red hs ((u.system red hs).index i) := rfl

theorem orbitLabel_tensor (i : d.Λ) (x : R) :
    (1:L) ⊗ₜ[K] ((orbitLabel u red hs (orbitOf red d i)).val x) =
      ∑ j ∈ (u.system red hs).orbit i, geometricProjection u j ((1:L) ⊗ₜ[K] x) :=
  ground_tensor u red hs i x

end
end PhaseTwo.CartanStar
