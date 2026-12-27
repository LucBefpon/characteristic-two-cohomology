import PhaseTwo.IsotypicGrouped
import PhaseTwo.IsotypicMove
import PhaseTwo.IsotypicMatrix

/-! # Equal multiplicities on each orbit, even for a nonsplit Levi -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open GroundFiltration GroundSection
variable {E B N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {W : G.frobeniusTwist.Representation N} {m : ℤ} {c : F.P → ℕ}
    (s : Split d W m c)
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.frobeniusTwist.Isomorphism (H.extendField E)}
open HeightKernel GaloisLayer
variable [FiniteDimensional K E] [IsGalois K E] 
    (t : Pair V P Q) (p : Change j t.layer W)
    {R : Type} [CommRing R] [Algebra K R] (b : R ≃ₗ[K] Piece P Q)
    [Algebra.FiniteType E B] [CharP L 2] (red : G.Reductive) (hs : UpperField.Matches F σ)

theorem move_multiplicity (τ : E ≃ₐ[K] E) (i : s.support) :
    c ((grouped s t p b red hs).action τ i).val = c i.val := by
  let r := splitRows s red hs
  have he := p.corner_finrank b r.columns τ i
  rw [r.corner_finrank,r.corner_finrank] at he
  exact (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp he

theorem orbit_multiplicity {i l : s.support}
    (h : (grouped s t p b red hs).index i = (grouped s t p b red hs).index l) : c i.val = c l.val := by
  obtain ⟨τ,rfl⟩ := ((grouped s t p b red hs).orbit i l).mp h
  exact move_multiplicity s t p b red hs τ l

include p red hs in
theorem grouped_with_change [Module.Finite K (Piece P Q)] :
    ∃ (a : Decomposition V P Q) (u : Grouped j s a),
      u.change.e = p.e ∧ ∀ i l, u.index i = u.index l → c i.val = c l.val := by
  let e := (Module.finBasis K (Piece P Q)).equivFun.symm
  exact ⟨_,grouped s t p e red hs,rfl,fun _ _ => orbit_multiplicity s t p e red hs⟩
end
end PhaseTwo.Isotypic
