import PhaseTwo.ManuscriptLateSpinTransport

/-! # Corollaries 12.4 and 12.5, isomorphism for the scheme preimage -/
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
open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
variable {r : ℕ} {p : Pf.Mat n K} {w : SO.Vec n K}
open CharTwo.AstraSprint.Lines
open Spin (parameter Cover equation)
open SO (RankPoint Locus locusIdeal)
open Pf (Polys evaluation)
open CharTwo.Vertex CharTwo.FamilyFields PhaseTwo.Clauses

theorem variable_mem (r : ℕ) (i : G.Index) :
    M.out r (G.polyD.restrict (MvPolynomial.X i)) ∈ (M.send r).range := by
  have he : G.polyD.restrict (MvPolynomial.X i) = linear (G.model.basis.coord i) := by
    apply cone_ext
    intro x
    rw [coneEval_poly,linear_eval,Restricted.atVector_X]
    rfl
  rw [he]
  change G.model.basis.coord i ∈ M.available r
  rw [M.all_available]
  exact Submodule.mem_top

theorem send_surjective (r : ℕ) : Function.Surjective (M.send r) := by
  intro a
  change a ∈ (M.send r).range
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (M.preideal r) a
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective b
  change M.out r (G.polyD.restrict p) ∈ _
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq =>
    rw [map_add,map_add]
    exact (M.send r).range.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul]
    exact (M.send r).range.mul_mem hp (M.variable_mem r i)

def iso (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r) :
    Cover K n r alt ≃ₐ[K] M.Preimage r :=
  AlgEquiv.ofBijective (M.send r) ⟨M.send_injective hr hn he,M.send_surjective r⟩

theorem preimage (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r) :
    IsDomain (M.Preimage r) ∧ IsIntegrallyClosed (M.Preimage r) ∧ Gorenstein (M.Preimage r) := by
  let e := M.iso hr hn he
  obtain ⟨hd,hi,hg⟩ := Spin.preimage K hr hn he
  let := Function.Injective.isDomain _ e.symm.injective
  exact ⟨inferInstance,IsIntegrallyClosed.of_equiv e.toRingEquiv,
    gorenstein_equiv e.symm.toRingEquiv hg⟩

theorem cone_of_bound (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r)
    (h : ∀ x, G.rsq x = 0 → (M.op x).rank ≤ r) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  have hz : Function.Injective (M.out r) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have hh : y ∈ M.preideal r := Ideal.Quotient.eq_zero_iff_mem.mp hy
    rw [M.preideal_zero h] at hh
    exact hh
  let u := AlgEquiv.ofBijective (M.out r) ⟨hz,Ideal.Quotient.mkₐ_surjective _ _⟩
  obtain ⟨hd,hi,hg⟩ := M.preimage hr hn he
  let := Function.Injective.isDomain _ u.injective
  exact ⟨IsIntegrallyClosed.of_equiv u.symm.toRingEquiv,gorenstein_equiv u.toRingEquiv hg⟩

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
