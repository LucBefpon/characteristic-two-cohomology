import PhaseTwo.DLeviNegated
import CharTwo.SymbolSchemeTorus

/-! # Containment of the entire maximal torus over all coefficient algebras -/

namespace PhaseTwo.DLevi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi
open LeviCheck.Position
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {L : AffineGroup K B}
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {M : AffineGroup K C}
    {F : G.Flag} {J : L.Flag} {P : M.Flag} {d : F.Data} {a : J.Data} {b : P.Data}
    {ι : L.Hom G} {μ : M.Hom G} {e : J.P ≃ₗ[ℤ] F.P} {f : P.P ≃ₗ[ℤ] F.P}
open _root_.PhaseTwo.Rep
variable {w : F.P ≃ₗ[ℤ] F.P}


omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem torus_iff [Infinite K] {r : ℕ} (T : G.Torus r) (hc : ι.ClosedImmersion) :
    T.τ.range ≤ (ι.point (R := K)).range ↔ ∀ (R : Type) [CommRing R] [Algebra K R],
      (T.splitMap.hom R).range ≤ (ι.point (R := R)).range := by
  constructor
  · intro h R _ _
    rw [T.splitMap_range]
    intro x hx
    apply (hc.points x).mpr
    intro a ha
    exact (Hull.points _ _).mp hx a (show a ∈ Hull.ideal T.τ.range from
      fun y hy => (hc.points y).mp (h hy) ha)
  intro h
  rw [← T.splitMap_ground]
  exact h K

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem torus_over (h : NegatedRoots d w ι) (R : Type) [CommRing R] [Algebra K R] :
    (F.T.splitMap.hom R).range ≤ (ι.point (R := R)).range :=
  (torus_iff _ h.1).mp h.2.1 R


end
end PhaseTwo.DLevi
