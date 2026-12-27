import PhaseTwo.ManuscriptLateSpinDifferential

/-! # Corollaries 12.4 and 12.5, the preimage in ordinary matrix coordinates -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

open CharTwo.AffineGroup.Representation CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets
open Minors (Letter)
open SO (Index)
open CharTwo.AstraSprint.Lines
variable {r : ℕ}

theorem matrix_preideal (r : ℕ) :
    Small.preideal G r M.differential = M.preideal r := by
  let p := evalMatrix (K := K) M.differential
  let t := evalMatrix (K := K) (SO.universalOp K n alt)
  have hp : p = M.toSO.comp t := by
    apply AlgHom.ext
    intro a
    apply cone_ext (G := G)
    rintro ⟨x,hx⟩
    change coneEval x hx (evalMatrix (K := K) M.differential a) =
      coneEval x hx (M.toSO (t a))
    rw [← AlgHom.comp_apply,evalMatrix_comp,M.differential_at,← AlgHom.comp_apply,M.toSO_eval,
      ← AlgHom.comp_apply,SO.eval_operator (M.alt_P _)]
    rfl
  have ht : M.toSO = p.comp (restore K n alt) := by
    apply AlgHom.ext
    intro a
    apply cone_ext (G := G)
    rintro ⟨x,hx⟩
    change coneEval x hx (M.toSO a) =
      coneEval x hx (evalMatrix (K := K) M.differential (restore K n alt a))
    rw [← AlgHom.comp_apply,M.toSO_eval,← AlgHom.comp_apply,evalMatrix_comp,M.differential_at,
      ← AlgHom.comp_apply,op,restore_eval _ (M.alt_v x)]
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change p f ∈ M.preideal r
    rw [hp,AlgHom.comp_apply]
    apply Ideal.mem_map_of_mem
    rw [SO.locus_test]
    intro P v h
    simp only [SO.matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker] at hf
    rw [← AlgHom.comp_apply,SO.eval_operator h.1]
    exact hf _ ((SO.locus_coordinates _).mpr ⟨P,v,h,rfl⟩)
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  change M.toSO f ∈ Small.preideal G r M.differential
  rw [ht,AlgHom.comp_apply]
  apply Ideal.mem_map_of_mem
  simp only [SO.matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker]
  intro T h
  obtain ⟨P,v,hp,rfl⟩ := (SO.locus_coordinates _).mp h
  rw [← AlgHom.comp_apply,restore_eval _ hp.2.1]
  exact (SO.locus_test K f).mp hf _ _ hp

theorem ordinary_preimage (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r) :
    Small.Result M.red (Small.preideal G r M.differential) := by
  rw [M.matrix_preideal]
  obtain ⟨_,hn,hg⟩ := M.preimage hr hn he
  obtain ⟨x,_,hx⟩ := M.orbit_closure hr ‹r ≤ n› he
  exact ⟨hn,hg,x,hx⟩

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
