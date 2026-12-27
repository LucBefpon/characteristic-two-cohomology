import PhaseTwo.CartanStarSlice
import PhaseTwo.CartanStarAction

/-! # A geometric commutant criterion for a chart over an intermediate field -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open WeightBlock HeightField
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

include red hs
omit [Algebra K L] [IsScalarTower K E L]

theorem diagonal_tower (i : d.Λ) (T : Module.End L (L ⊗[E] (E ⊗[K] R)))
    (he : ∀ g x, test (action E X) L g (T x) = T (test (action E X) L g x))
    (hJ : ∀ m x, x ∈ ((J m).baseChange E).baseChange L →
      T x ∈ ((J m).baseChange E).baseChange L) :
    ∃ c : L, ∀ z, (project u.iso i).baseChange L (T z) =
      c • (project u.iso i).baseChange L z := by
  obtain ⟨x,_,hx,hn⟩ := highest u.iso (red.extendField E) hs i
  apply lift_diagonal T _ hx hn
  intro f
  let sep := ((G.extendField E).extendField L).separating_of_smooth
    ((red.extendField E).extendField L).smooth
  have ht : (action E X).rep.Intertwines (action E X).rep (sliced T f) := by
    apply sliced_rational
    apply (Representation.intertwines_points sep _ _ _).mpr
    intro g y
    rw [scalar_points,scalar_points]
    exact he g y
  obtain ⟨c,hc⟩ := (diagonal_iff u.iso (red.extendField E) hs (sliced T f)).mp
    ⟨(twist_iff (red.extendField E).smooth u.factor _).mpr ht,
      fun m z hz => (GaloisProjection.submodule_iff _ _).mp
        (hJ m _ (Submodule.tmul_mem_baseChange_of_mem (1:L) hz)) f⟩
  exact ⟨c i,hc i⟩

end
end PhaseTwo.CartanStar
