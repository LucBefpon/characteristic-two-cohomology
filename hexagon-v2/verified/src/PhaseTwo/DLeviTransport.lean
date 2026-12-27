import PhaseTwo.DRefineCartan
import PhaseTwo.CoverUniversalFieldDerived
import CharTwo.SymbolPairCoherence

/-! # Transport of D(4) under a change of presentation of the group -/

namespace PhaseTwo.DLevi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.CoverField
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {L : AffineGroup K B}
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {M : AffineGroup K C}
    {F : G.Flag} {J : L.Flag} {P : M.Flag} {d : F.Data} {a : J.Data} {b : P.Data}
    {ι : L.Hom G} {μ : M.Hom G} {e : J.P ≃ₗ[ℤ] F.P} {f : P.P ≃ₗ[ℤ] F.P}


def derived (redL : L.Reductive) (redM : M.Reductive) (u : L.Isomorphism M) :
    (Commutator.group redL).Isomorphism (Commutator.group redM) where
  hom := derivedMap redL redM u.hom
  inv := derivedMap redM redL u.inv
  left := by rw [← derivedMap_comp, u.left, derivedMap_id]
  right := by rw [← derivedMap_comp, u.right, derivedMap_id]

omit [IsAlgClosed K] in
theorem derived_over (redL : L.Reductive) (redM : M.Reductive) (u : L.Isomorphism M) :
    (Commutator.incl redM).comp (derived redL redM u).hom = u.hom.comp (Commutator.incl redL) :=
  derivedMap_commute redL redM _

theorem transport (redL : L.Reductive) (redM : M.Reductive) (u : L.Isomorphism M)
    (a : J.Data) (b : P.Data) :
    (TypeAC a ↔ TypeAC b) ∧
    (EtaleCover (Commutator.group redL) ↔ EtaleCover (Commutator.group redM)) := by
  let := Commutator.finite redL
  let := Commutator.finite redM
  exact ⟨DRefine.type_transport (u.matching redM J P) a b redL redM,
    EtaleCover.iso_iff (derived redL redM u)⟩

theorem criterion (redL : L.Reductive) (redM : M.Reductive) (u : L.Isomorphism M)
    (a : J.Data) (b : P.Data) :
    TypeAC a ∧ EtaleCover (Commutator.group redL) ↔
    TypeAC b ∧ EtaleCover (Commutator.group redM) := by
  obtain ⟨ht,he⟩ := transport redL redM u a b
  exact and_congr ht he


end
end PhaseTwo.DLevi
