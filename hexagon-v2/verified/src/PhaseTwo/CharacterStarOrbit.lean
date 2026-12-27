import PhaseTwo.CharacterStarGalois
import PhaseTwo.IsotypicStarTransport

/-! # Orbits and stabilizer fields over arbitrary algebraically closed comparison fields -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
open HeightConjugate CartanStar
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A E L : Type} [Field K] [CommRing A] [Algebra K A] {H : AffineGroup K A}
    [Field E] [Algebra K E] [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
variable [Algebra.FiniteType K A] [CharP E 2] [CharP L 2] [IsAlgClosed L] (red : H.Reductive)
    {F : ((H.extendField E).extendField L).Flag}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

theorem orbit_equiv [Normal K E] (i j : F.P) :
    (∃ τ : E ≃ₐ[K] E, onLattice red hs τ i = j) ↔
      ∃ σ : L ≃ₐ[K] L, based red F σ i = j := by
  constructor
  · rintro ⟨τ,hτ⟩
    exact ⟨liftTo L τ,hτ⟩
  rintro ⟨σ,hσ⟩
  refine ⟨σ.restrictNormal E,?_⟩
  rw [onLattice_of_lift red hs (σ := σ) (fun x => (σ.restrictNormal_commutes E x).symm)]
  exact hσ

section
variable {R : Type} [CommRing R] [Algebra K R] {X : H.AlgebraAction R}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R} {d : F.Data}
    (u : WeightBlock.Chart X J P d) [Normal K E]

theorem chart_field (i : d.Λ) (x : E) :
    x ∈ (u.system red hs).field i ↔ ∀ σ : L ≃ₐ[K] L, based red F σ i.val = i.val →
      σ (algebraMap E L x) = algebraMap E L x := by
  rw [GaloisBlock.System.mem_field]
  constructor
  · intro h σ he
    have hm := (restrict_stabilizer u red hs σ i).mpr he
    rw [← σ.restrictNormal_commutes E,h _ ((u.system red hs).mem_stabilizer.mp hm)]
  intro h τ ht
  have hi : based red F (liftTo L τ) i.val = i.val :=
    (onLattice_move red hs u τ i).trans (congrArg Subtype.val ht)
  apply (algebraMap E L).injective
  rw [← liftTo_apply τ,h _ hi]

theorem chart_index [FiniteDimensional K E] (i j : d.Λ) :
    (u.system red hs).index i = (u.system red hs).index j ↔
      ∃ σ : L ≃ₐ[K] L, based red F σ i.val = j.val := by
  rw [eq_comm,GaloisBlock.System.index_iff,GaloisBlock.System.mem_orbit,← orbit_equiv red hs]
  apply exists_congr
  intro τ
  rw [onLattice_move red hs u,Subtype.ext_iff]

end

open Isotypic FrobeniusAction GroundFiltration HeightKernel GaloisLayer
variable [CharP K 2] {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]
    {V : H.frobeniusTwist.Representation M}
    {W : (H.extendField E).frobeniusTwist.Representation N}
    {d : F.Data} {m : ℤ} {c : F.P → ℕ} {s : Split d W m c} {P Q : Submodule K M}
    {a : Decomposition V P Q} (g : Grouped (baseIso (G := H) E red.smooth) s a)

theorem layer_move (τ : E ≃ₐ[K] E) (i : s.support) :
    onLattice red hs τ i.val = (g.action τ i).val :=
  (IsotypicStar.star red hs g (liftTo_apply τ) i).symm

include hs in
theorem layer_index [Normal K E] (i j : s.support) :
    g.index i = g.index j ↔ ∃ σ : L ≃ₐ[K] L, based red F σ i.val = j.val := by
  rw [eq_comm,g.orbit,← orbit_equiv red hs]
  apply exists_congr
  intro τ
  rw [layer_move red hs g,Subtype.ext_iff]

end
end PhaseTwo.CharacterStar
