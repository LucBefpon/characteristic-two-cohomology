import PhaseTwo.OrbitFieldMarkedPairFinite
import PhaseTwo.ManuscriptLateSpinConjugate

/-! # Corollaries 12.4 and 12.5, the scheme preimage is a single orbit closure -/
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

theorem ideal_test (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r) (f : G.Cone) :
    f ∈ M.preideal r ↔ ∀ x : Null G, M.On r x.val → coneEval x.val x.property f = 0 := by
  constructor
  · exact fun hf _ hx => M.preideal_le hx hf
  intro h
  let := Spin.locus_domain (K := K) (n := n) (r := r) (alt := alt)
  let := Spin.locus_char (K := K) (n := n) (r := r) (alt := alt)
  let := (M.preimage hr hn he).1
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change M.out r f = 0
  apply eq_zero_of_pow_eq_zero (n := 2)
  obtain ⟨z,hz⟩ := M.send_surjective r (M.out r f)
  obtain ⟨a,ha⟩ := Spin.square_base (parameter K n r alt) z
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (locusIdeal K n r alt) a
  rw [← hz,← map_pow,ha,M.send_incl]
  have hh : M.out r (f^2) = M.out r (M.toSO q) := by
    rw [map_pow,← hz,← map_pow,ha,M.send_incl]
    rfl
  have hd : f^2 - M.toSO q ∈ M.preideal r := Ideal.Quotient.eq.mp hh
  rw [map_eq_zero_iff _ (M.base_injective r)]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [SO.locus_test]
  intro p w hp
  obtain ⟨x,hx,rfl,rfl⟩ := M.project_onto hp
  have ht : coneEval x hx.1 (f^2 - M.toSO q) = 0 := M.preideal_le hx hd
  rw [map_sub,map_pow,h ⟨x,hx.1⟩ hx,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero,
    ← AlgHom.comp_apply,M.toSO_eval] at ht
  exact ht

def orbitIdeal (x : Null G) := Orbit.ideal (G.coneAction M.red.smooth) (coneEval x.val x.property)

theorem contains (x : Null G) (hx : M.On r x.val) : M.preideal r ≤ M.orbitIdeal x := by
  intro f hf
  change pull M.red x f = 0
  apply M.sep
  intro g
  rw [pull_apply,map_zero]
  exact M.preideal_le (M.stable hx g) hf

theorem orbit_closure (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r) :
    ∃ x : Null G, M.On r x.val ∧ M.preideal r = M.orbitIdeal x := by
  classical
  let := (M.preimage hr hn he).1
  let S := {I : Ideal G.Cone | ∃ x : Null G, M.On r x.val ∧ M.orbitIdeal x = I}
  have hs : S ⊆ OrbitField.coneClosures M.red := by
    rintro _ ⟨x,_,rfl⟩
    exact OrbitField.cone_point M.red _
  let := OrbitFieldMarkedPair.finite_cone M.red
  let := (Set.toFinite _ |>.subset hs).fintype
  by_contra h
  have hh (I : S) : ∃ f : G.Cone, f ∈ I.val ∧ M.out r f ≠ 0 := by
    obtain ⟨x,hx,hi⟩ := I.property
    have hl : ¬ I.val ≤ M.preideal r :=
      fun hl => h ⟨x,hx,le_antisymm ((M.contains x hx).trans_eq hi) hl |>.trans hi.symm⟩
    obtain ⟨f,hf,hg⟩ := Set.not_subset.mp hl
    exact ⟨f,hf,fun hz => hg (Ideal.Quotient.eq_zero_iff_mem.mp hz)⟩
  choose f hf hg using hh
  have hz : (∏ I, f I) ∈ M.preideal r := by
    rw [M.ideal_test hr hn he]
    intro x hx
    let I : S := ⟨M.orbitIdeal x,⟨x,hx,rfl⟩⟩
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ I)
    have hj : pull M.red x (f I) = 0 := hf I
    have h1 := congrArg (1 : G.Point K).eval hj
    rw [pull_apply,map_zero] at h1
    exact (congrArg (fun y : Null G => coneEval y.val y.property (f I))
      (show x = tr x 1 from Subtype.ext (localAd_one _).symm)).trans h1
  have h0 : M.out r (∏ I, f I) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
  rw [map_prod] at h0
  exact (Finset.prod_ne_zero_iff.mpr fun I _ => hg I) h0

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
