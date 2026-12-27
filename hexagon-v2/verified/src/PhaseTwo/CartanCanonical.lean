import PhaseTwo.CartanIntrinsic

/-! # The simultaneous decomposition and the canonical degree pair of each summand -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}

structure Canonical (X : G.AlgebraAction R) (J : ℤ → Submodule K R) (P : ℕ → Submodule K R) :
    Prop where
  commutes : ∀ T ∈ endomorphisms X J, ∀ U ∈ endomorphisms X J, T.comp U = U.comp T
  orthogonal : ∀ {a b : Label X J}, a ≠ b → a.val.comp b.val = 0
  separate : ∀ {x y : R}, (∀ a : Label X J, a.val x = a.val y) → x = y
  finite : ∀ x, (Function.support fun a : Label X J => a.val x).Finite
  size : ∀ a : Label X J, Module.Finite K (part a)
  unique : ∀ a : Label X J, ∃! k : ℤ × ℕ, part a ≤ J k.1 ⊓ P k.2
  off : ∀ (a : Label X J) (k : ℤ × ℕ), ¬ part a ≤ J k.1 ⊓ P k.2 →
    ∀ x ∈ J k.1 ⊓ P k.2, a.val x = 0

namespace Chart
variable (u : Chart X J P d)
variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist} (hs : UpperField.Matches F σ)
variable [FiniteDimensional K E] [IsGalois K E]
include u red hs

theorem part_iff (a : (u.system red hs).Index) (k : ℤ × ℕ) :
    part (u.labels red hs a) ≤ J k.1 ⊓ P k.2 ↔
      (d.height ((u.system red hs).choose a).val,d.charDegree ((u.system red hs).choose a)) = k := by
  have h := (u.gradeHeight red hs).pair (u.gradeDegree red hs)
  refine ⟨fun he => ?_,fun he => he ▸ h.piece_layer a⟩
  by_contra hn
  apply (u.system red hs).projection_nonzero a
  apply LinearMap.ext
  intro x
  have hp := he (show (u.system red hs).projection a x ∈ part (u.labels red hs a)
    from ⟨x,rfl⟩)
  exact (LinearMap.congr_fun ((u.system red hs).projection_idem a) x).symm.trans
    (h.projection_away a k _ hp hn)

theorem canonical : Canonical X J P where
  commutes _ hT _ hU := (u.system red hs).commutant_commutes (u.commutant red hs) hT hU
  orthogonal := by
    intro a b h
    obtain ⟨i,rfl⟩ := (u.labels red hs).surjective a
    obtain ⟨j,rfl⟩ := (u.labels red hs).surjective b
    exact (u.system red hs).projection_orth (fun e => h (congrArg (u.labels red hs) e))
  separate h := (u.system red hs).projection_separate fun a => h (u.labels red hs a)
  finite := u.components red hs
  size := by
    intro a
    obtain ⟨i,rfl⟩ := (u.labels red hs).surjective a
    exact u.piece_finite red hs i
  unique := by
    intro a
    obtain ⟨i,rfl⟩ := (u.labels red hs).surjective a
    exact ⟨_,(u.part_iff red hs i _).mpr rfl,fun k hk => ((u.part_iff red hs i k).mp hk).symm⟩
  off := by
    intro a k hn x hx
    obtain ⟨i,rfl⟩ := (u.labels red hs).surjective a
    exact ((u.gradeHeight red hs).pair (u.gradeDegree red hs)).projection_away i k x hx
      (fun h => hn ((u.part_iff red hs i k).mpr h))

end Chart
end
end PhaseTwo.WeightBlock
