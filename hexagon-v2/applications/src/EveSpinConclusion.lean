import EveSpinIndependence

/-! The B ∩ L conjugation is essential even when p.n is exactly g. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open _root_.PhaseTwo.DerivedCover
open CharTwo.AffineGroup.Flag
open Direct (exponents)
variable [IsAlgClosed K] [Algebra.FiniteType K A] {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}

theorem Realized.distinct {red : G.Reductive} {u : Fin n → J.P}
    (s : Realized π red d g w u r false) (x : Null G)
    (hx : project π x.val = printed K n r alt) :
    tr x g ≠ x ∧ (expPoint red x).val ≠ g ∧
      ∀ hg : g^2 = 1, project π (psiPoint red ⟨g,hg⟩).val ≠ printed K n r alt := by
  obtain ⟨z,hz,-⟩ := s.cell.lifts true
  have ho := (s.cell.ordered x hx).1
  have hno := (s.opposite z hz).2.1
  obtain ⟨ht,he⟩ := s.cell.reversal x z hx hz
  have hn : (expPoint red x).val ≠ g := by
    intro e
    rw [e,mul_assoc,mul_inv_cancel,mul_one] at he
    exact hno (he ▸ s.cell.atLift)
  refine ⟨fun h => hno ((h.symm.trans ht) ▸ ho),hn,fun hg hp => hn ?_⟩
  have eq := (s.cell.lifts false).unique hx hp
  rw [eq,expPoint_psiPoint]

#print axioms Realized.distinct
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
