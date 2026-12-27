import PhaseTwo.ManuscriptTableGRoots
import PhaseTwo.ManuscriptTableSpRank

/-!
# Reflection labels and the mod-two ranks in G₂

The long root θ has simple coordinates (3,2) and the short root
orthogonal to the long node has coordinates (2,1). Their reflections
equal the negatives of the two simple reflections.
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

theorem pair_theta (red : G.Reductive) (i j : ℤ) :
    Lattice.pair (rt ht i j) (d.coroot (rt ht 3 2)) = j := by
  have h : d.coroot (rt ht 3 2) = ht.corootMap (g2PosCoroot 5) := by
    rw [rt_map,← g2PosCoroot_eq]
    exact ht.coroot_eq red (g2PosRoot_mem 5)
  rw [h,ht.pair_any_corootMap,Fin.sum_univ_two,HasType.simpleCoroot,HasType.simpleCoroot,
    pair₀,pair₁]
  change (2*i - 3*j) * 1 + (2*j - i) * 2 = j
  ring

theorem pair_short (red : G.Reductive) (i j : ℤ) :
    Lattice.pair (rt ht i j) (d.coroot (rt ht 2 1)) = i := by
  have h : d.coroot (rt ht 2 1) = ht.corootMap (g2PosCoroot 3) := by
    rw [rt_map,← g2PosCoroot_eq]
    exact ht.coroot_eq red (g2PosRoot_mem 3)
  rw [h,ht.pair_any_corootMap,Fin.sum_univ_two,HasType.simpleCoroot,HasType.simpleCoroot,
    pair₀,pair₁]
  change (2*i - 3*j) * 2 + (2*j - i) * 3 = i
  ring

theorem long_action (red : G.Reductive) (i j : ℤ) :
    d.rootReflection (rt ht 3 2) (rt ht i j) = rt ht (i-3*j) (-j) := by
  rw [reflection_apply,pair_theta ht red,times,minus,rt_eq]
  omega

theorem short_action (red : G.Reductive) (i j : ℤ) :
    d.rootReflection (rt ht 2 1) (rt ht i j) = rt ht (-i) (j-i) := by
  rw [reflection_apply,pair_short ht red,times,minus,rt_eq]
  omega

theorem long_label (red : G.Reductive) (sc : SimplyConnected ht)
    (hw : ∀ i, w i = -d.rootReflection (ht.simple 0) i) (x : F.P) :
    w x = d.rootReflection (rt ht 3 2) x := by
  obtain ⟨i,j,rfl⟩ := coordinates ht sc x
  rw [hw,refl₀,neg,long_action ht red,rt_eq]
  omega

theorem short_label (red : G.Reductive) (sc : SimplyConnected ht)
    (hw : ∀ i, w i = -d.rootReflection (ht.simple 1) i) (x : F.P) :
    w x = d.rootReflection (rt ht 2 1) x := by
  obtain ⟨i,j,rfl⟩ := coordinates ht sc x
  rw [hw,refl₁,neg,short_action ht red,rt_eq]
  omega

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem primitive (i : Fin 2) : ¬ ∃ x : F.P, ht.simple i = x+x := by
  rintro ⟨x,hx⟩
  have he := congrArg (fun b => Lattice.pair b (ht.simpleCoroot (1-i))) hx
  change Lattice.pair (ht.simple i) (ht.simpleCoroot (1-i)) =
    Lattice.pair (x+x) (ht.simpleCoroot (1-i)) at he
  rw [add_pair,HasType.simpleCoroot,HasType.simple,HasType.simple,ht.cartan,g2Cartan_eq] at he
  have h : g2Cartan i (1-i) = -1 ∨ g2Cartan i (1-i) = -3 := by fin_cases i <;> decide
  omega

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem rank (sc : SimplyConnected ht) (i : Fin 2)
    (hw : ∀ x, w x = -d.rootReflection (ht.simple i) x) : a_w w = 1 :=
  rank_one hw ⟨sc.omega i,(sc.pair_omega i i).trans (ite_eq_left rfl)⟩ (primitive ht i)

end PhaseTwo.ManuscriptTable.GTwo
