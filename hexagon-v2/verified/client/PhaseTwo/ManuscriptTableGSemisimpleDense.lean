import PhaseTwo.ManuscriptTableGSpan

/-!
# Density on the semisimple class

The Borel and the shifted centralizer give every torus weight in
the tangent space. This gives the regular-function test for density
of the Borel orbit at the order-three representative.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

namespace SemisimpleClass

variable {p : d.RootGroups} {z : Kˣ} {a : F.P} {x : G.lie}

theorem weight (red : G.Reductive) (sc : SimplyConnected ht) (h : p.RootSpaces)
    (h₃ : z^3 = 1) (hx : F.T.Weight a x) (hne : x ≠ 0) :
    x ∈ space F ((p.root _ (short_root ht red)).minus.u 1) (toral ht z) := by
  by_cases ha : a = 0
  · subst a
    let := red.domain
    obtain ⟨rank,_⟩ := root_structure K G red F d
    exact borel (diagonal (rank.central _ hx) F.torus_plus)
  have hm := (d.mem_signedRoots _).mpr (h.support _ ha _ hne hx)
  obtain ⟨i,j,rfl⟩ := coordinates ht sc a
  rcases (signed ht red i j).mp hm with hp|hp
  · exact borel (upper h ((positive ht red _ _).mpr hp) hx)
  have he : (i = -3 ∨ (i = 0 ∧ j = -1)) ∨
      (i = -1 ∧ (j = 0 ∨ j = -1)) ∨ (i = -2 ∧ j = -1) := by
    unfold Positive at hp
    omega
  rcases he with he|⟨rfl,hj⟩|⟨rfl,rfl⟩
  · exact bottom ht red h h₃ _ he hm hx
  · exact middle ht red h h₃ (j := j-1) (by omega) (by rwa [sub_add_cancel])
  obtain ⟨c,rfl⟩ := h.minus _ (short_root ht red) x (by rw [neg]; exact hx)
  exact (space _ _ _).smul_mem c
    (torus_move ht _ red (p.root _ (ht.simple_mem_roots 0)) z)

theorem span (red : G.Reductive) (sc : SimplyConnected ht) (h : p.RootSpaces)
    (h₃ : z^3 = 1) (x : G.lie) :
    x ∈ space F ((p.root _ (short_root ht red)).minus.u 1) (toral ht z) := by
  obtain ⟨S,v,hv,he⟩ := F.T.ad_expansion x
  exact he ▸ (space _ _ _).sum_mem (fun i hi =>
    weight ht red sc h h₃ (hv i hi).1 (hv i hi).2)

theorem borel_dense (red : G.Reductive) (sc : SimplyConnected ht) (h : p.RootSpaces)
    (h₃ : z^3 = 1) :
    let u := (p.root _ (short_root ht red)).minus.u 1
    let y := u * toral ht z * u⁻¹
    ∀ f : A, (∀ b ∈ F.plus, (b*y*b⁻¹).eval f = 0) →
      ∀ g : G.Point K, (g*y*g⁻¹).eval f = 0 :=
  dense red (span ht red sc h h₃)

end SemisimpleClass
end PhaseTwo.ManuscriptTable.GTwo
