import PhaseTwo.CartanProjectSize

/-! # The torus weights in one split Cartan summand -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open GroundSection GroundCharacter WeightBlock

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}

theorem space_dual {r : ℕ} (τ : (splitTorus K r).Hom G) (V : G.AlgebraAction R)
    (a : Lattice r) (x : R) : x ∈ space τ V a ↔
    ∀ u : (splitTorus K r).Dual,
      V.rep.action (τ.dual u) x = u.lin (AddMonoidAlgebra.single a 1) • x := by
  change UpperField.Weight τ V a x ↔ _
  constructor
  · intro hx u
    rw [← V.alongHom_action]
    change Bar.FiniteGroup.slice u.lin ((V.alongHom τ).ρ x) = _
    rw [hx,Bar.FiniteGroup.slice_simple]
  intro h
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  rw [Bar.FiniteGroup.slice_simple]
  let u := Dual.ofLin (splitTorus K r) v
  change (V.alongHom τ).rep.action u x = _
  rw [V.alongHom_action]
  exact h u

variable [CharP K 2] {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    {X : G.frobeniusTwist.AlgebraAction R}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (p : GroundSection.Isomorphism d X J P)

theorem read_weight (a : F.P) (x : R) :
    x ∈ space σ X a ↔ ∀ i,
      read d i (p.equiv x) ∈ space σ G.frobeniusTwist.leftRegular a := by
  constructor
  · intro hx i
    rw [space_dual] at hx ⊢
    intro u
    rw [← read_action,hx,map_smul,map_smul]
  intro h
  rw [space_dual]
  intro u
  apply read_ext p
  intro i
  rw [read_action,map_smul,map_smul]
  exact (space_dual _ _ _ _).mp (h i) u

theorem occurs_iff (i : d.Λ) (a : F.P) :
    (∃ x : R, x ∈ space σ X a ∧ project p i x = x ∧ x ≠ 0) ↔
    (induced d i.val ⊓ space σ G.frobeniusTwist.leftRegular a) ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x,hx,hp,hn⟩
    refine ⟨read d i (p.equiv x),⟨(p.equiv x).property i,(read_weight p _ _).mp hx i⟩,?_⟩
    intro hz
    apply hn
    apply read_ext p
    intro j
    rw [map_zero,map_zero]
    by_cases h : j = i
    · exact h.symm ▸ hz
    rw [← hp,away p h]
  rintro ⟨x,⟨hx,hw⟩,hn⟩
  let y : (family d).space i := ⟨x,hx⟩
  let z := p.equiv.symm ((family d).incl i y)
  have hp : project p i z = z := of_single p i y
  have hz : read d i (p.equiv z) = x := by
    rw [show p.equiv z = _ from p.equiv.apply_symm_apply _,GroundSection.read,LinearMap.comp_apply,
      IndexedAlgebra.component_incl]
    rfl
  refine ⟨z,?_,hp,fun h => hn (by rw [← hz,h,map_zero,map_zero])⟩
  rw [read_weight p]
  intro j
  by_cases h : j = i
  · rw [h,hz]
    exact hw
  rw [← hp,away p h]
  exact Submodule.zero_mem _

end
end PhaseTwo.CartanStar
